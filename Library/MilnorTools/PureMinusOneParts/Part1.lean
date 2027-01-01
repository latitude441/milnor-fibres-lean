/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step53.PresApi
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Main
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step58.MainOpt
public import Library.ParkingComplex.Step25.Dom
public import Library.ParkingComplex.Step25.PFD
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step32.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.ParkingComplex.Step60.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.ParkingComplex.Step11.Main
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step26.Main
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step11.Iso
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step7.Basic
public import Library.ParkingComplex.Step10.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step6.LesMaps
public import Library.ParkingComplex.Step6.LesExact
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step2.CsContract
public import Library.ParkingComplex.Step10.Main
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step24.Glue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Bridge
public import Library.MilnorBase.RootSystem.PositiveDefinite

@[expose] public section

/-!
# Convexity, the rank function and the dimension of the untwisted orbit complexes

HAND PROOF. `W` is a finite irreducible Coxeter group with a two-colouring, `Γ` the cluster complex on the almost positive roots, `λ_a = c_w x_a` the signed weight of the label `a`, and `K(F, u)` the complex of the orbits of `u` in the positive cluster complex (`piece`), `F` one of the two reflections. `J` is the
colour class of `F`: white for `S`, black for `SR`. `(L, u)` is a normal form if `u ∈ W_L` and the fixed space of `u` is that of `W_L` (`IsNF`). For a normal form, `ρ(u, L)` (`rhoL`) is the number of `j ∈ J` outside `L`, plus the largest value of `N_L` on the `W_L`-class of `u`; `N_L(y)` is the number of the positive roots `a` of
`W_L`, orthogonal to `α_k` for `k ∈ L ∖ J`, for which `y` changes the sign of the `J`-part `a_J`. The file contains many definitions and support lemmas, and four closed theorems with the parts below. The other named statements that the file only defines are proved, or used as hypotheses, in other files.

(A) Wall convexity (`unitProof_ConvAll`). Let `T + a` and `T + b` be adjacent clusters with `t_a λ_a + t_b λ_b = ∑ c_w λ_w`, `t_a, t_b > 0`, and let `r` be a root. Then `∑ c_w |(λ_w, r)| ≤ t_a |(λ_a, r)| + t_b |(λ_b, r)|`.
(1) If the numbers `(λ_w, r)` with `c_w > 0` all have one sign, the inequality follows by evaluation of the relation at `r` (`abs_wall_of_sign`). This is so if these labels are on one level of the rotation (`one_level_wall`).
(2) The labels are the roots `β_t(j)`, where `t` is a level and `j` a node of the colour of the level (`belt_level`). Let `a` be on level `A` and `b` on level `B`, `A ≤ B`. Follow the reflection that belongs to `a` from level to level, as a root `Z_t` in the simple coordinates of the level. It starts at `-α_i` and ends at `α_k`, and
between these levels it stays positive: a change of the sign gives a third label that completes `T` to a cluster, and there are only two (`tracked_positive`).
(3) So the relation of `a` and `b` is a sum, with the nonnegative coefficients `Z_t`, of relations with positive terms on one level; the sum telescopes (`cost_between`, `wall_decomposition`). By (1) each summand satisfies the inequality, so the sum does also (`abs_of_decomposition`).
A consequence is `supporting_forms`: for each cluster `C` and each finite set `R` of roots there is a linear form that is equal to `∑_(r ∈ R) |(λ_a, r)|` for `a ∈ C` and is not larger than this for the other labels. Go from `C` to a cluster with the label along a straight line (`directedGalleries`); the value does not decrease at a wall.

(B) `ρ` does not depend on the normal form (`unitProof_RhoInv`). Two normal forms of conjugate elements have conjugate parabolic subgroups (`para_map_of_nf`).
(1) A conjugation by an element of `W_L` does not change the maximum (`rho_inner`). Each other transporter is a product of such elements and elementary moves: `L` is replaced by `L + s - t`, and the move is the longest element of a connected set `M` of nodes in `L + s`, with `s, t ∈ M`. Use induction on the length: a transporter `d ≠ 1` has a
descent `s ∉ L`, and one move makes it shorter (`elementary_descent`, `decomposition_of_descent`).
(2) If the longest element of `M` keeps the colours, it carries the counted roots to counted roots up to sign, so `ρ` does not change (`movePreserving`).
(3) If it changes the colours, `M` has two nodes or is a path with an even number of nodes and all edges of order `3`. This is a case analysis of the diagram with the positive definite Gram form (`diagram_cases`). On both sides the nodes of `M` contribute `1`. If the node that is left out is in `J`, there is no counted root in the rest of `M`;
if not, there is exactly one, and a conjugate of the element changes the sign of its `J`-part. For the path this is a computation with the roots `α_p + ... + α_q` and with the element as a cycle (`pathIntervalRoots_proof`, `ellipticPathShift_proof`). The part of the diagram orthogonal to `M` contributes the same on both sides
(`moveSwapping_of_path`).

(C) The link of a face of negative simple labels (`unitProof_NLinkStep`). Let `A` be a face with only labels `-α_k`, `k ∈ J`, and let `dim K + 1 = ρ` hold for all ranks below `n`. For the types `I` of `A`, `|I| = |A|`, the link of `A` is the join of the orbit complexes of the components of the parabolic of the other nodes, and
`dim + 1` is additive (`link_components`). Bring each component into normal form. The number `ρ` is `|I|` plus the sum of the numbers `ρ` of the components, because the counted roots are the disjoint union of those of the components (`component_nstar`, `component_nodes`). By (B) this is the number for `(L, u)`. So `dim lk(A) + |A| + 1 = ρ`
for rank at most `n`.

(D) The lower bound `ρ(u, L) ≤ dim K(F, u) + 1` if `J ⊆ L` (`unitProof_DimLowerJL`). As conjugate elements have isomorphic complexes, it is sufficient to find a face with at least `N_L(u)` vertices.
(1) `L` is the full set: the counted roots are on one level of the rotation, so they are pairwise compatible, and in one sheet each gives a vertex that `u` fixes (`orthogonalPositiveCompat`, `factor_count`).
(2) `L` is smaller. Each vector is in the relative interior of exactly one cone of `Γ` in root coordinates (`rootFanCarriers3`): induction on the rank at a vector with a negative coordinate, and the products of the reflections of one colour for the others; uniqueness by `basis3Unique`. Let `d` be a positive combination of the counted roots, and
let `d'` be its image under the product of the reflections of one colour. The labels of the cone of `d + d'` give a face of `K(F, u)`, and the directions of its vertices span a space that contains `d_J` (`counted_firstBlock_of_carrierAt3`). There is a finite number of such spaces, so one of them contains `d_J` for all `d` (`cone_subspace_cover`). The
`J`-parts of the counted roots are linearly independent; so this face has at least `N_L(u)` vertices.
(3) Step (2) needs that the projection to the coordinates in `L` carries each cone of `Γ` into a cone of `Γ`. Delete one node at a time. Each Coxeter chamber is in exactly one maximal cone (`unique_chamber_cluster4`), and the deletion of a node is a meet or a join with a fixed element in the weak order. So it is sufficient that "in the same maximal
cone" is a congruence for these operations (`clusterChamberCongruence5`, `positiveNodeDeletion3_of_cluster_congruence4`).
(4) For the congruence, each class has a smallest and a largest element, given by the signs of the positive roots at the labels of the cone (`chamberEndpoints5`), and these signs are monotone in the weak order (`endpointSignsMonotone5_of_time_exchange`). The monotony uses one order of the labels in which, for each positive root, the positive values
come before the negative values (`rayTime5`), and an exchange relation `A a + B b = ∑ v_c c` with `v_c ≥ 0` (`exchangePositiveOfCount5`).
(5) The sign `v_c ≥ 0`: let `S` be a face with `n - 2` labels. The number of the labels that extend `S` is at least two more than the number of the positive roots orthogonal to `S`. This is by induction on the rank, after a rotation that brings a label to a negative simple root (`linkRootCount5`). A negative `v_c` allows at most one more
(`signRayCount5`), which is a contradiction.

The other sections have lemmas for later files: the order of the blocks and the old and new faces (`stage_excision`, `new_iff_chamber`), the pieces of the root hyperplanes (`rootShard_iff_cutRegion_subset`), the uniqueness of the carrier of a vector (`carrier_subset`), and the span of the roots orthogonal to a face (`cluster_flat`,
`faceWall_of_clusterFlat`). Some basic lemmas occur more than once, in different namespaces.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Rel

variable {V : Type*} [LinearOrder V]

abbrev relChains (B A : Finset (Finset V)) (n : ℤ) : Type _ :=
  Chains (B \ A) n

def relBd (B A : Finset (Finset V)) (m n : ℤ) : relChains B A m →ₗ[ℤ] relChains B A n :=
  bd (B \ A) m n

abbrev relHomology (B A : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (relBd B A n (n - 1)) ⧸
    (LinearMap.range (relBd B A (n + 1) n)).comap (LinearMap.ker (relBd B A n (n - 1))).subtype

end Rel

section Lin

variable (Q : CoxFactor)

/-- The geometric representation of `u ∈ Q`. -/
noncomputable def grp (u : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation Q.cs u

noncomputable def dlin (δ : Equiv.Perm Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ δ

/-- `p = v D` acting on points (`pieceT` applies `δ` first, then `u`). -/
noncomputable def pLin (u : Q.G) (δ : Equiv.Perm Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (grp Q u).comp (dlin Q δ)

/-- `Fix(s p) = 0` (`s = 1`: `Fix(p) = 0`; `s = -1`: `Fix(-p) = 0`). -/
def FixTriv (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ) : Prop :=
  ∀ x, pLin Q u δ x = s • x → x = 0

/-- MIXED: `Fix(p) ≠ 0` and `Fix(-p) ≠ 0`. -/
def Mixed (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  ¬ FixTriv Q u δ 1 ∧ ¬ FixTriv Q u δ (-1)

/-- `-1 ∈ W`. -/
def HasMinusOne : Prop :=
  ∃ w : Q.G, ∀ x, grp Q w x = -x

/-- END SWAP class: `δ ≠ 1` and not the half rotation (for a colour-keeping involution: the end swaps of
`D_(2l)`, block-layer sheet 1.2). -/
def IsEndSwap (δ : Equiv.Perm Q.B) : Prop :=
  δ ≠ 1 ∧ ¬ ∀ i, δ i = F16.opp Q.cs Set.univ i

/-- NORMAL FORM (untwisted and twisted, sheet 1.5): `δ(L) = L`, `u ∈ Q_L`, `Fix(p) = Fix(Q_L) ∩ Fix(δ)`. -/
def IsNF (L : Finset Q.B) (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i, i ∈ L ↔ δ i ∈ L) ∧ u ∈ F16.parabolic Q.cs ↑L ∧
    ∀ x, pLin Q u δ x = x ↔ ((∀ i ∈ L, grp Q (Q.cs.simple i) x = x) ∧ dlin Q δ x = x)

/-- `k ∈ J`: white for `F = S`, black for `F = SR` (`true` = black). -/
def InJ (F : F16.Refl) (k : Q.B) : Prop :=
  Q.chi.colour k = (match F with | F16.Refl.S => false | F16.Refl.SR => true)

/-- `c_w`, the product of the white simple reflections. -/
noncomputable def cw : Q.G := Q.chi.prod false

/-- Right descent: `l(z s_k) < l(z)`. -/
def DR (z : Q.G) (k : Q.B) : Prop :=
  Q.cs.length (z * Q.cs.simple k) < Q.cs.length z

/-- The roots `Φ_L` of `Q_L`. -/
def PhiL (L : Finset Q.B) : Set (Q.B →₀ ℝ) :=
  {β | ∃ w ∈ F16.parabolic Q.cs ↑L, ∃ i ∈ L, grp Q w (simpleRoot i) = β}

end Lin

section Blocks

variable (Q : CoxFactor)

/-- The face `σ` (a set of atoms) lies in the sheet `S_u`: every vertex is `(a, u x_a)`. -/
def InSheet (u : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ A ∈ σ, ∀ x ∈ A.val, x.pt = grp Q u (xv Q.chi x.root)

/-- `σ` lies in a sheet over the block `Q_L b`. -/
def InBlock (L : Finset Q.B) (b : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∃ g ∈ F16.parabolic Q.cs ↑L, InSheet Q (g * b) σ

/-- `κ(Q_L b) = min { l(g b c_w) : g ∈ Q_L }`. -/
noncomputable def kap (L : Finset Q.B) (b : Q.G) : ℕ :=
  sInf {n | ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * b * cw Q) = n}

/-- `z` is a minimum of the frame coset `Q_L b c_w` (the block minimum `z_0`). -/
def IsBlockMin (L : Finset Q.B) (b z : Q.G) : Prop :=
  (∃ g ∈ F16.parabolic Q.cs ↑L, z = g * b * cw Q) ∧ Q.cs.length z = kap Q L b

/-- A linear extension of `κ` on the blocks, ties in any order: `tb` is constant exactly on the right cosets
`Q_L b` and strictly increasing in `κ`. -/
def IsBlockOrder (L : Finset Q.B) (tb : Q.G → ℕ) : Prop :=
  (∀ b b', tb b = tb b' ↔ b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L) ∧ ∀ b b', kap Q L b < kap Q L b' → tb b < tb b'

variable (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)

open Classical in
/-- `U_β`, `β = Q_L b`, in the member `K = piece Q (some F) u δ`. -/
noncomputable def Ublk (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u δ).filter (InBlock Q L b)

open Classical in
/-- `K_<β`: the union of the blocks before `β` in the order `tb` (VOID before the first block). -/
noncomputable def Kbefore (tb : Q.G → ℕ) (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u δ).filter (fun σ => ∃ b', tb b' < tb b ∧ InBlock Q L b' σ)

open Classical in
/-- `O_β = U_β ∩ K_<β`. -/
noncomputable def Oblk (tb : Q.G → ℕ) (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (Ublk Q F u δ L b).filter (fun σ => σ ∈ Kbefore Q F u δ L tb b)

/-- An N-ATOM: a nonempty atom all of whose vertices carry an N-label `-α_k`, `k ∈ J`. -/
def IsNAtom (A : AtomOf (CPFVtx Q.B)) : Prop :=
  A.val.Nonempty ∧ ∀ x ∈ A.val, ∃ k, InJ Q F k ∧ x.root = -simpleRoot k

/-- `k` is a type of the atom `A`. -/
def HasType (A : AtomOf (CPFVtx Q.B)) (k : Q.B) : Prop :=
  ∃ x ∈ A.val, x.root = -simpleRoot k

open Classical in
/-- `A_β`: the N-atoms of the faces of `U_β`. -/
noncomputable def Ablk (b : Q.G) : Finset (AtomOf (CPFVtx Q.B)) :=
  ((Ublk Q F u δ L b).biUnion id).filter (IsNAtom Q F)

open Classical in
/-- `M_β`: the faces of `U_β` with no N-atom. -/
noncomputable def Mblk (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (Ublk Q F u δ L b).filter (fun σ => ∀ A ∈ σ, ¬ IsNAtom Q F A)

open Classical in
/-- `M'_β = {τ ∈ M_β : A_β ∪ τ is old}`. -/
noncomputable def Mpblk (tb : Q.G → ℕ) (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (Mblk Q F u δ L b).filter (fun τ => Ablk Q F u δ L b ∪ τ ∈ Kbefore Q F u δ L tb b)

open Classical in
/-- `R`: the atoms of `A_β` with a type in `D_R(z_0)`. -/
noncomputable def Rblk (b z : Q.G) : Finset (AtomOf (CPFVtx Q.B)) :=
  (Ablk Q F u δ L b).filter (fun A => ∃ k, HasType Q A k ∧ DR Q z k)

/-- J-DESCENT at `z_0`: a whole `δ`-orbit `{k, δ k}` of `J` inside `D_R(z_0)` (untwisted: one `k ∈ J`). -/
def JDescent (z : Q.G) : Prop :=
  ∃ k, InJ Q F k ∧ DR Q z k ∧ DR Q z (δ k)

/-- A CORE BLOCK: N-free and no J-descent. -/
def IsCoreBlock (b z : Q.G) : Prop :=
  Ablk Q F u δ L b = ∅ ∧ ¬ JDescent Q F δ z

/-- β has a NEW face. -/
def NewFace (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∃ σ ∈ Ublk Q F u δ L b, σ ∉ Oblk Q F u δ L tb b

/-- An N-FACE (VERSION 4): a nonempty face all of whose atoms are N-atoms (the N-simplex `A_β` of a block is one). -/
def IsNFace (A : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, IsNAtom Q F a

/-- **N-FACE PURITY (P_N)** of `X` (VERSION 4; purity Theorem 5(a), the form the split link reduction uses):
`dim lk_X(A) = dim X - |A|` for every N-face `A` of `X`, i.e. every N-face lies in a face of dimension `dim X`. -/
def NFacePure (X : Finset (Finset (AtomOf (CPFVtx Q.B)))) : Prop :=
  ∀ A ∈ X, IsNFace Q F A → dim (link X A) = dim X - (A.card : ℤ)

end Blocks

section Conv

variable (Q : CoxFactor)

/-- A CLUSTER: a maximal face of the cluster complex `Γ = gammaC`. -/
def IsCluster (C : Finset (Q.B →₀ ℝ)) : Prop :=
  C ∈ gammaC Q.chi ∧ ∀ C' ∈ gammaC Q.chi, C ⊆ C' → C = C'

/-- `λ_a = c_w x_a`. -/
noncomputable def lam (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (cw Q) (xv Q.chi a)

/-- **CONV** (sheet 1.15, wall form): for every root `r` and adjacent clusters `W ∪ {a}`, `W ∪ {b}` with
`t_a λ_a + t_b λ_b = Σ_w c_w λ_w`, `t_a, t_b > 0`: `t_a |(λ_a, r)| + t_b |(λ_b, r)| ≥ Σ_w c_w |(λ_w, r)|`. -/
def CONV : Prop :=
  ∀ r ∈ roots Q.cs, ∀ (Wf : Finset (Q.B →₀ ℝ)) (a b : Q.B →₀ ℝ), a ∉ Wf → b ∉ Wf → a ≠ b →
    IsCluster Q (insert a Wf) → IsCluster Q (insert b Wf) →
      ∀ (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ), 0 < ta → 0 < tb →
        ta • lam Q a + tb • lam Q b = ∑ w ∈ Wf, c w • lam Q w →
          ∑ w ∈ Wf, c w * |F16.CoxeterMatrix.geometricForm Q.M (lam Q w) r| ≤
            ta * |F16.CoxeterMatrix.geometricForm Q.M (lam Q a) r| +
              tb * |F16.CoxeterMatrix.geometricForm Q.M (lam Q b) r|

end Conv

def ConvAll : Prop :=
  ∀ Q : CoxFactor, CONV Q

def Pure_NoMinusOne : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ¬ HasMinusOne Q → NFacePure Q F (piece Q (some F) u 1)

/-- **NF-TW** [hand: Lemma TC REBUILT (sheet 2.4); existence of a twisted normal form: sheet 1.5, not separately checked]:
every mixed end-swap member is isomorphic to a mixed member in twisted normal form. -/
def NF_Tw : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 →
    IsEndSwap Q δ → Mixed Q u δ →
      ∃ (u' : Q.G) (L : Finset Q.B), IsNF Q L u' δ ∧ Mixed Q u' δ ∧
        SimpIso (piece Q (some F) u' δ) (piece Q (some F) u δ)

open Classical in
/-- `a_J`: the `J`-part of `a` (its coefficients on the `α_j`, `j ∈ J`; `J` white for `F = S`, black for `F = SR`). -/
noncomputable def partJ (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  a.filter (InJ Q F)

/-- `Φ^(K+)(Q_L)`: the positive roots of `Q` supported on `L` (the positive roots of `Q_L`) orthogonal to `α_k` for every
`k ∈ L \ J`. -/
def PhiKL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) : Set (Q.B →₀ ℝ) :=
  {a | a ∈ F16.positiveRoots Q.cs ∧ (∀ i, i ∉ L → a i = 0) ∧
    ∀ k ∈ L, ¬ InJ Q F k → F16.CoxeterMatrix.geometricForm Q.M a (simpleRoot k) = 0}

/-- `N_(Q_L)(y) = #{a ∈ Φ^(K+)(Q_L) : y a_J = -a_J}`. -/
noncomputable def NL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (y : Q.G) : ℕ :=
  {a | a ∈ PhiKL Q F L ∧ grp Q y (partJ Q F a) = -partJ Q F a}.ncard

/-- `N*_(Q_L)(v)`: the maximum of `N_(Q_L)` over the `Q_L`-class of `v`. -/
noncomputable def NstarL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (v : Q.G) : ℕ :=
  sSup {n | ∃ g ∈ F16.parabolic Q.cs ↑L, NL Q F L (g * v * g⁻¹) = n}

open Classical in
/-- `ρ(v, L) = #(J \ L) + N*_(Q_L)(v)` (mixdim section 0; the same value at every normal form of the class, mixdim
Theorem 6). -/
noncomputable def rhoL (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (v : Q.G) : ℕ :=
  (Finset.univ.filter (fun j => InJ Q F j ∧ j ∉ L)).card + NstarL Q F L v

def UB0 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ φ ∈ piece Q (some F) u 1,
      (∀ z : Q.G, InSheet Q z φ → ∀ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ piece Q (some F) u 1 →
        InSheet Q z {A} → ¬ IsNAtom Q F A) →
      φ.card ≤ rhoL Q F L u

/-- **DIM' below rank `n`**: `dim K + 1 = ρ(v, L)` for every untwisted member `K = K_Q(F, v)` of rank `< n` at every normal
form `(L, v)` (mixdim Theorem 8 (DIM'); every kind of `v`). -/
def DimRhoBelow (n : ℕ) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), Fintype.card Q.B < n → IsNF Q L u 1 →
    dim (piece Q (some F) u 1) + 1 = (rhoL Q F L u : ℤ)

/-- **N-FACE LINK DIMENSION below rank `n`**: `dim lk_K(A) + |A| + 1 = ρ(v, L)` for every N-face `A` of every untwisted
member of rank `< n` in normal form `(L, v)`. -/
def NFaceDimBelow (n : ℕ) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), Fintype.card Q.B < n → IsNF Q L u 1 →
    ∀ A ∈ piece Q (some F) u 1, IsNFace Q F A →
      dim (link (piece Q (some F) u 1) A) + (A.card : ℤ) + 1 = (rhoL Q F L u : ℤ)

def RhoInv : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L L' : Finset Q.B) (u g : Q.G), IsNF Q L u 1 → IsNF Q L' (g * u * g⁻¹) 1 →
    rhoL Q F L u = rhoL Q F L' (g * u * g⁻¹)

/-- **U22l, THE N-LINK STEP** [hand: purity Lemma 4 (L4, REBUILT: `lk_K(A) ≅ K_(P_I)(F, z⁻¹ v z)`), JOIN (members of
reducible parabolics are joins of the components' members, dim + 1 additive), mixdim Lemma 7 (lift: `ρ_(P_j) = ρ_Q - 1`),
Theorem 3 (component sum), with INV]: DIM' below rank `n` gives the N-face link dimension up to rank `n`. -/
def NLinkStep : Prop :=
  RhoInv → ∀ n, DimRhoBelow n → NFaceDimBelow (n + 1)

def DimLowerJL : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → (∀ j, InJ Q F j → j ∈ L) →
    (rhoL Q F L u : ℤ) ≤ dim (piece Q (some F) u 1) + 1

open Classical in
/-- An F-FIXED atom (hand: `F c = c`, `P_c = 0`, `λ_c = M_c`): all its vertices carry one and the same root. -/
def IsFFixed (Q : CoxFactor) (A : AtomOf (CPFVtx Q.B)) : Prop :=
  (A.val.image CPFVtx.root).card = 1

/-- `c_K`: the product of the simple reflections of the class `K` that `F` moves (black for `S`, white for `SR`). -/
noncomputable def cK (Q : CoxFactor) (F : F16.Refl) : Q.G :=
  Q.chi.prod (match F with | F16.Refl.S => true | F16.Refl.SR => false)

/-- `F b = c_K b` on vectors. -/
noncomputable def cKb (Q : CoxFactor) (F : F16.Refl) (v : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (cK Q F) v

/-- The kit form `( , )`. -/
noncomputable def bf (Q : CoxFactor) (x y : Q.B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm Q.M x y

/-- A positive root of the kit. -/
def IsPosRoot (Q : CoxFactor) (v : Q.B →₀ ℝ) : Prop :=
  v ∈ roots Q.cs ∧ ∀ i, 0 ≤ v i

/-- The atom `A` carries the root `a` (some vertex of `A` has root `a`). -/
def HasRoot (Q : CoxFactor) (A : AtomOf (CPFVtx Q.B)) (a : Q.B →₀ ℝ) : Prop :=
  ∃ x ∈ A.val, x.root = a

/-- `ω_m` in kit normalisation: `(x, α_i) = δ_(i m)` for every simple root. -/
def IsOmega (Q : CoxFactor) (m : Q.B) (x : Q.B →₀ ℝ) : Prop :=
  ∀ i, bf Q x (simpleRoot i) = if i = m then 1 else 0

noncomputable def omegaV (Q : CoxFactor) (m : Q.B) : Q.B →₀ ℝ :=
  Classical.epsilon (IsOmega Q m)

open Classical in
/-- `e_L = Σ_{m ∉ L} ω_m` (dominant; stabiliser exactly `Q_L`, sheet 1.5). -/
noncomputable def eL (Q : CoxFactor) (L : Finset Q.B) : Q.B →₀ ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m => m ∉ L), omegaV Q m

/-- The frame vector `q = z_0⁻¹ e_L` (sheet 1.6). -/
noncomputable def qv (Q : CoxFactor) (L : Finset Q.B) (z : Q.G) : Q.B →₀ ℝ :=
  grp Q z⁻¹ (eL Q L)

/-- `E = Fix(Q_L)`: the vectors fixed by every `s_i`, `i ∈ L`. -/
noncomputable def EL (Q : CoxFactor) (L : Finset Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  ⨅ i ∈ L, LinearMap.ker (grp Q (Q.cs.simple i) - LinearMap.id)

/-- `v' = z_0⁻¹ v z_0` (the member's `v` is the kit's `u`). -/
def vpr (Q : CoxFactor) (u z : Q.G) : Q.G :=
  z⁻¹ * u * z

/-- `P_b = (λ_b - λ_(F b)) / 2` for a B-label `b` (`F b = c_K b`; sheet 1.4). -/
noncomputable def Pv (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (1 / 2 : ℝ) • (lam Q b - lam Q (cKb Q F b))

/-- `M_b = (λ_b + λ_(F b)) / 2` for a B-label `b` (sheet 1.4). -/
noncomputable def Mv (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (1 / 2 : ℝ) • (lam Q b + lam Q (cKb Q F b))

/-- `ε_J`: `-1` for `S`, `+1` for `SR` (lineold section 0). -/
def epsJ (F : F16.Refl) : ℝ :=
  match F with | F16.Refl.S => -1 | F16.Refl.SR => 1

/-- The atom weight of an F-fixed label: `λ_a = (ε_J / 2) a_J` (new1 Lemma R; lineold (I2)). -/
noncomputable def lamFix (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (epsJ F / 2) • partJ Q F a

/-- A negative root of the kit. -/
def IsNegRoot (Q : CoxFactor) (v : Q.B →₀ ℝ) : Prop :=
  v ∈ roots Q.cs ∧ ∀ i, v i ≤ 0

/-- `omegaV` has its defining property whenever some vector has it. -/
theorem omegaV_spec (Q : CoxFactor) (m : Q.B) (h : ∃ x, IsOmega Q m x) : IsOmega Q m (omegaV Q m) :=
  Classical.epsilon_spec h

open Classical in
/-- `(e_L, α_i) = 0` for `i ∈ L` and `1` for `i ∉ L`, once the dual basis exists. -/
theorem eL_pair (Q : CoxFactor) (L : Finset Q.B) (h : ∀ m, ∃ x, IsOmega Q m x) (i : Q.B) :
    bf Q (eL Q L) (simpleRoot i) = if i ∈ L then 0 else 1 := by
  have hs : ∀ m, bf Q (omegaV Q m) (simpleRoot i) = if i = m then 1 else 0 :=
    fun m => omegaV_spec Q m (h m) i
  unfold eL
  unfold bf at hs ⊢
  rw [map_sum, LinearMap.sum_apply]
  simp only [hs]
  rw [Finset.sum_ite_eq]
  by_cases hi : i ∈ L <;> simp [hi]

/-- Membership in `E`: fixed by every `s_i`, `i ∈ L`. -/
theorem mem_EL (Q : CoxFactor) (L : Finset Q.B) (x : Q.B →₀ ℝ) :
    x ∈ EL Q L ↔ ∀ i ∈ L, grp Q (Q.cs.simple i) x = x := by
  simp [EL, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- `grp Q z` undoes `grp Q z⁻¹`. -/
theorem grp_inv_apply (Q : CoxFactor) (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z (grp Q z⁻¹ x) = x := by
  show (grp Q z * grp Q z⁻¹) x = x
  unfold grp
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- A kit root is nonzero. -/
theorem root_ne_zero' (Q : CoxFactor) {v : Q.B →₀ ℝ} (hv : v ∈ roots Q.cs) : v ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hv
  intro h
  have h2 : grp Q w⁻¹ (grp Q w (simpleRoot i)) = simpleRoot i := by
    have := grp_inv_apply Q w⁻¹ (simpleRoot i)
    rwa [inv_inv] at this
  have h3 : grp Q w (simpleRoot i) = 0 := h
  rw [h3, map_zero] at h2
  have h4 : (simpleRoot i : Q.B →₀ ℝ) i = 0 := by rw [← h2]; rfl
  simp [simpleRoot] at h4

/-- `ε_J / 2 ≠ 0`. -/
theorem epsJ_half_ne_zero (F : F16.Refl) : epsJ F / 2 ≠ 0 := by
  cases F <;> norm_num [epsJ]

/-- `λ_b = P_b + M_b`. -/
theorem Pv_add_Mv (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ) : Pv Q F b + Mv Q F b = lam Q b := by
  unfold Pv Mv
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ, smul_smul]
  norm_num

end HXRF

namespace HXU06

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Fan

variable (Q : CoxFactor)

noncomputable def gf : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) :=
  F16.CoxeterMatrix.geometricForm Q.M

/-- The closed cone `pos S` of a finite set of vectors, as a set of functions `Q.B → ℝ`. -/
def coneF (S : Finset (Q.B →₀ ℝ)) : Set (Q.B → ℝ) :=
  {y | ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ v, 0 ≤ t v) ∧ y = ⇑(∑ v ∈ S, t v • v)}

open Classical in
/-- `Σ_t`: the union of the cones `pos Λ_T = pos {λ_a : a ∈ T}` (`T` a face of the cluster complex `Δ(Q) = gammaC`,
`λ_a = c_w x_a`) that lie in the hyperplane `t^⊥`. -/
def SigmaT (t : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {y | ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, gf Q t (lam Q a) = 0) ∧ y ∈ coneF Q (T.image (lam Q))}

/-- `Z_N := ⋃_(t ∈ N) Σ_t`. -/
def ZN (N : Set (Q.B →₀ ℝ)) : Set (Q.B → ℝ) :=
  {y | ∃ t ∈ N, y ∈ SigmaT Q t}

/-- `N` is an INVERSION SET: `N = {r ∈ Φ⁺ : w r < 0}` for some `w ∈ W`. -/
def IsInvSet (N : Set (Q.B →₀ ℝ)) : Prop :=
  ∃ w : Q.G, ∀ r, r ∈ N ↔ r ∈ positiveRoots Q.cs ∧ ¬ IsNonneg (grp Q w r)

end Fan

def ShardConv : Prop :=
  ∀ (Q : CoxFactor) (N : Set (Q.B →₀ ℝ)), IsInvSet Q N →
    ∀ y ∉ ZN Q N, Convex ℝ (connectedComponentIn (ZN Q N)ᶜ y)

section Omega

variable (Q : CoxFactor) (F : F16.Refl)

/-- The colour of `J` (`InJ`): white (`false`) for `F = S`, black (`true`) for `F = SR`. -/
def jcol : F16.Refl → Bool
  | F16.Refl.S => false
  | F16.Refl.SR => true

/-- `c_K`, the product of the reflections of the other colour class `K`. -/
noncomputable def cK : Q.G :=
  Q.chi.prod (!(jcol F))

/-- An `Ω`-FACE: an `F`-invariant B-face of `Δ(Q)` (`F = c_K` on B-labels) -- a face of `gammaC` of positive roots
outside `Π_K`, mapped onto itself by `c_K`. -/
def IsOmFace (T : Finset (Q.B →₀ ℝ)) : Prop :=
  T ∈ gammaC Q.chi ∧ (∀ a ∈ T, a ∈ positiveRoots Q.cs ∧ ∀ k, ¬ InJ Q F k → a ≠ simpleRoot k) ∧
    T.image (grp Q (cK Q F)) = T

open Classical in
/-- The atom `{a, c_K a}` of a root `a`. -/
noncomputable def atomOf (a : Q.B →₀ ℝ) : AtomOf (Q.B →₀ ℝ) :=
  ⟨{a, grp Q (cK Q F) a}⟩

open Classical in
/-- `Ω`: the complex of the `Ω`-faces, each a set of atoms (the triangulated orthant simplex, Lemma Omega). -/
noncomputable def Omega : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  ((gammaC Q.chi).filter (IsOmFace Q F)).image (fun T => T.image (atomOf Q F))

/-- `N_q = {r ∈ Φ⁺ : (r, q) < 0}` (nonempty iff `q` is off the dominant restricted chamber `C_0`). -/
def Nq (q : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {r | r ∈ positiveRoots Q.cs ∧ gf Q r q < 0}

end Omega

section Real

variable (Q : CoxFactor) (F : F16.Refl)

/-- `E = ℝ^J`. -/
abbrev EJ : Type :=
  {j : Q.B // InJ Q F j} → ℝ

/-- The position of a root: its `J`-coordinate vector. -/
def jpos (a : Q.B →₀ ℝ) : EJ Q F :=
  fun j => a j.1

end Real

/-- CF91 support: root evaluation `z ↦ (r, z)` on the function space carrying the λ-fan (a linear form; continuous since
`Q.B` is finite). -/
noncomputable def rootForm (Q : CoxFactor) (r : Q.B →₀ ℝ) : (Q.B → ℝ) →ₗ[ℝ] ℝ :=
  (gf Q r).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap

/-- CF91 support: the signed root form, `(p, true) ↦ (p.1, ·)` and `(p, false) ↦ -(p.1, ·)`. -/
noncomputable def signedForm (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) :
    (Q.B → ℝ) →ₗ[ℝ] ℝ := if p.2 then rootForm Q p.1 else -(rootForm Q p.1)

/-- CF91 support: `(p, s)` is a SUPPORTING CUT of the hyperplane `r^⊥`: `p ≠ r` is a positive root with
`r = k p + l b` (`b` a positive root, `k, l > 0`; `r` non-basic in a rank-two subsystem with basic root `p`), and every
λ-vector `λ_a` (`a` almost positive) lying in `r^⊥` is on the closed side chosen by the sign bit. -/
def SupportsShard (Q : CoxFactor) (r : Q.B →₀ ℝ) (p : (Q.B →₀ ℝ) × Bool) : Prop :=
  p.1 ∈ positiveRoots Q.cs ∧ p.1 ≠ r ∧
    (∃ b ∈ positiveRoots Q.cs, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • p.1 + l • b) ∧
    ∀ a ∈ aPos Q.cs, gf Q r (lam Q a) = 0 → 0 ≤ signedForm Q p (⇑(lam Q a))

/-- CF91 support: the part of the root hyperplane `r^⊥` cut out by every supporting cut. -/
def rankTwoCutRegion (Q : CoxFactor) (r : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {z | rootForm Q r z = 0 ∧ ∀ p, SupportsShard Q r p → 0 ≤ signedForm Q p z}

def CF91 : Prop :=
  ∀ (Q : CoxFactor), 2 < Fintype.card Q.B → ∀ r ∈ positiveRoots Q.cs,
    ∀ z ∈ rankTwoCutRegion Q r, ∃ T ∈ gammaC Q.chi,
      (∀ a ∈ T, gf Q r (lam Q a) = 0) ∧ z ∈ coneF Q (T.image (lam Q))

end HXU06

namespace TWM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The colour of the nodes of `J` (the colour of `N_F`): white (`false`) for `F = S`, black (`true`) for `F = SR`. -/
def jcol : F16.Refl → Bool
  | F16.Refl.S => false
  | F16.Refl.SR => true

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def corootPair (M : CoxeterMatrix B) (x : B →₀ ℝ) (i : B) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M x (F16.simpleRoot i) /
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot i)

open Classical in
/-- The fundamental weight `ω_m`: a vector with `(ω_m, α_j^∨) = 1` for `j = m` and `0` otherwise. -/
noncomputable def fundW (M : CoxeterMatrix B) (m : B) : B →₀ ℝ :=
  Classical.epsilon fun x : B →₀ ℝ => ∀ j : B, corootPair M x j = if j = m then 1 else 0

end Defs

end TWM

namespace TWC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `J = J^χ(F)`: the nodes of the colour `jcol F` of `N_F`. -/
noncomputable def jSet [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (F : F16.Refl) : Finset B :=
  Finset.univ.filter fun i => χ.colour i = TWM.jcol F

end Defs

end TWC

namespace TWU

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ε_i`: `+1` on black nodes, `-1` on white nodes. -/
def epsCol {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) : ℝ :=
  if χ.colour i = true then 1 else -1

/-- `λ`: the linear map with `λ(α_i) = ε_i ω_i`, i.e. `λ(a) = Σ_i ε_i a_i ω_i`. -/
noncomputable def lamV {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  x.sum fun i t => (t * epsCol χ i) • TWM.fundW M i

end Defs

end TWU

namespace TWJ

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **LD1** (DimJ; hand claim C3 of check 2 of the old-vertex thread, rebuilt by a fresh check): for every finite irreducible
Coxeter system `Q` with a bicolouring, `F ∈ {S, SR}`, `u ∈ Q` and every face `σ` of `K_Q(F, u)`: `σ` has at most `#J` atoms,
and if it has exactly `#J` atoms then `u² = 1`. -/
def LD1 : Prop :=
  ∀ (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G) (σ : Finset (F16.AtomOf (F16.CPFVtx Q.B))),
    σ ∈ F18.piece Q (some F) u 1 →
    σ.card ≤ (TWC.jSet Q.chi F).card ∧ (σ.card = (TWC.jSet Q.chi F).card → u * u = 1)

end TWJ

namespace TWK

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **LD2** (SmallVac; corollary of LD1): for every finite irreducible Coxeter system `Q` with a bicolouring, `F ∈ {S, SR}` with
`#J ≤ 2` and `u ∈ Q`: `dim K_Q(F, u) ≤ 1`, and `dim K_Q(F, u) = 1` forces `u² = 1`. -/
def LD2 : Prop :=
  ∀ (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G), (TWC.jSet Q.chi F).card ≤ 2 →
    F1.dim (F18.piece Q (some F) u 1) ≤ 1 ∧
      (F1.dim (F18.piece Q (some F) u 1) = 1 → u * u = 1)

end TWK


set_option linter.unnecessarySimpa false

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

set_option linter.unreachableTactic false

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U01Aux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable def oppPerm (Q : CoxFactor) : Equiv.Perm Q.B :=
  (F9.opp_univ_involutive Q.cs).1.toPerm (F16.opp Q.cs Set.univ)

lemma longest_mul_self16 (Q : CoxFactor) :
    longest Q.cs Set.univ * longest Q.cs Set.univ = 1 :=
  F9.Glue.longest_mul_self Q.cs

lemma longest_inv16 (Q : CoxFactor) :
    (longest Q.cs Set.univ)⁻¹ = longest Q.cs Set.univ :=
  F9.Glue.longest_inv Q.cs

lemma longest_simpleRoot16 (Q : CoxFactor) (i : Q.B) :
    grp Q (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot (oppPerm Q i) :=
  F9.longest_simpleRoot Q.cs i

lemma isColDiag_oppPerm (Q : CoxFactor) (heven : Even Q.chi.order) :
    IsColDiag Q (oppPerm Q) ∧ oppPerm Q * oppPerm Q = 1 := by
  have hopp := F9.opp_univ_involutive Q.cs
  have hcc := (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1.mp heven
  refine ⟨⟨fun i i' => hopp.2 i i', fun i => hcc i⟩, ?_⟩
  ext i
  exact hopp.1 i

lemma dlin_simpleRoot (Q : CoxFactor) (δ : Equiv.Perm Q.B) (i : Q.B) :
    dlin Q δ (simpleRoot i) = simpleRoot (δ i) := by
  simp [dlin, simpleRoot, Finsupp.lmapDomain_apply]

lemma grp_longest_comp_dlin_opp (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    grp Q (longest Q.cs Set.univ) (dlin Q (oppPerm Q) x) = -x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single i r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    have h1 : dlin Q (oppPerm Q) (Finsupp.single i (1 : ℝ)) = simpleRoot (oppPerm Q i) :=
      dlin_simpleRoot Q (oppPerm Q) i
    rw [h1]
    have h2 : grp Q (longest Q.cs Set.univ) (simpleRoot (oppPerm Q i)) =
        -simpleRoot (oppPerm Q (oppPerm Q i)) :=
      longest_simpleRoot16 Q (oppPerm Q i)
    have hopp2 : oppPerm Q (oppPerm Q i) = i := (F9.opp_univ_involutive Q.cs).1 i
    rw [h2, hopp2]
    simp [simpleRoot]

lemma grp_mul (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a * b) x = grp Q a (grp Q b x) := by
  simp [grp, map_mul, Module.End.mul_apply]

lemma form_eq_sum16 (Q : CoxFactor) (v x : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M v x =
      ∑ k ∈ v.support, v k * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

lemma finsupp_sum_apply {ι : Type*} (Q : CoxFactor) (s : Finset ι) (f : ι → (Q.B →₀ ℝ)) (k : Q.B) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  simp

lemma sum_simpleRoot_apply (Q : CoxFactor) (f : Q.B → ℝ) (S : Finset Q.B) (k : Q.B) :
    (∑ j ∈ S, f j • simpleRoot j) k = if k ∈ S then f k else 0 := by
  rw [finsupp_sum_apply]
  have hterm : ∀ j ∈ S, (f j • simpleRoot j) k = if j = k then f k else 0 := by
    intro j _
    rw [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hjk => ite_eq_right hjk) (fun h => absurd hk h), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j hj => ite_eq_right fun (h : j = k) => hk (h ▸ hj)

lemma form_simpleRoot_self (Q : CoxFactor) (j : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot j) = 1 := by
  unfold simpleRoot
  rw [F16.Glue.geometricForm_single_single, Q.M.diagonal j]
  simp

lemma form_simpleRoot_same_colour (Q : CoxFactor) {i j : Q.B}
    (hc : Q.chi.colour i = Q.chi.colour j) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) = 0 := by
  have hcomm := (Q.chi.comm i j hc).eq
  have hgrp := congrArg (fun g => grp Q g (simpleRoot j)) hcomm
  rw [grp_mul, grp_mul] at hgrp
  have hsi_j : grp Q (Q.cs.simple i) (simpleRoot j) =
      simpleRoot j - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)) • simpleRoot i := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply]
  have hsj_j : grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply, form_simpleRoot_self Q j]
    simp [two_smul]
  have hsj_i : grp Q (Q.cs.simple j) (simpleRoot i) =
      simpleRoot i - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i)) • simpleRoot j := by
    rw [grp, F16.Glue.geometricRepresentation_simple_apply]
  rw [hsj_j, map_neg] at hgrp
  nth_rw 2 [hsi_j] at hgrp
  rw [hsi_j, map_sub, map_smul, hsj_j, hsj_i] at hgrp
  have hc_i := congrArg (fun f : Q.B →₀ ℝ => f i) hgrp
  simp only [Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hc_i
  have hsi : simpleRoot i i = 1 := by simp [simpleRoot]
  have hsj : simpleRoot j i = 0 := by simp [simpleRoot, Ne.symm hij]
  rw [hsi, hsj] at hc_i
  ring_nf at hc_i
  linarith

lemma grp_prod_simpleRoot_same_colour (Q : CoxFactor) (b : Bool) {j : Q.B}
    (hj : Q.chi.colour j = b) : grp Q (Q.chi.prod b) (simpleRoot j) = -simpleRoot j := by
  rw [grp, F44.Bridge.prod_apply]
  rw [Finset.sum_eq_single j]
  · rw [form_simpleRoot_self Q j]; simp [two_smul]
  · intro i hi hij
    have hi_col : Q.chi.colour i = b := (Finset.mem_filter.mp hi).2
    rw [form_simpleRoot_same_colour Q (hi_col.trans hj.symm) hij, mul_zero, zero_smul]
  · intro hnj
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnj

lemma simpleRoot_inj (Q : CoxFactor) {i j : Q.B}
    (h : simpleRoot i = simpleRoot j) : i = j := by
  have h1 := congrArg (fun f : Q.B →₀ ℝ => f i) h
  simp only [simpleRoot, Finsupp.single_apply, ite_true] at h1
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h1
  linarith

end U01Aux

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U02Aux

variable (Q : CoxFactor)

@[simp] theorem dlin_one (x : Q.B →₀ ℝ) : dlin Q 1 x = x := by
  change Finsupp.mapDomain id x = x
  simp

@[simp] theorem pLin_one (u : Q.G) (x : Q.B →₀ ℝ) : pLin Q u 1 x = grp Q u x := by
  simp [pLin]

@[simp] theorem grp_one (x : Q.B →₀ ℝ) : grp Q 1 x = x := by simp [grp]

theorem grp_mul (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a*b) x = grp Q a (grp Q b x) := by simp [grp, Module.End.mul_apply]

def pointStab (U : Submodule ℝ (Q.B →₀ ℝ)) : Subgroup Q.G where
  carrier := {g | ∀ x ∈ U, grp Q g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x hx
    rw [grp_mul, hb x hx, ha x hx]
  inv_mem' := by
    intro a ha x hx
    have h := congrArg (grp Q a⁻¹) (ha x hx)
    simpa [← grp_mul] using h.symm

noncomputable abbrev fixed (u : Q.G) : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (grp Q u - LinearMap.id)

@[simp] theorem mem_fixed (u : Q.G) (x : Q.B →₀ ℝ) : x ∈ fixed Q u ↔ grp Q u x = x := by
  simp [fixed, sub_eq_zero]

@[simp] theorem act_one (v : CPFVtx Q.B) : act Q.cs 1 v = v := by
  cases v
  simp [act]

@[simp] theorem dact_one (v : CPFVtx Q.B) : dact 1 v = v := by
  cases v with
  | mk r p =>
    change CPFVtx.mk (Finsupp.mapDomain id r) (Finsupp.mapDomain id p) = _
    simp

end U02Aux

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U03Aux

theorem face_in_sheet {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u δ) :
    ∃ b, InSheet Q b σ := by
  classical
  have hc := (Finset.mem_filter.mp hσ).2
  obtain ⟨⟨f, b⟩, _, hfb⟩ := Finset.mem_image.mp hc
  refine ⟨b, ?_⟩
  intro A hA x hx
  have hx' : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  rw [← hfb] at hx'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
  rfl

theorem face_in_block {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    (L : Finset Q.B) {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u δ) :
    ∃ b, σ ∈ Ublk Q F u δ L b := by
  classical
  obtain ⟨b, hb⟩ := face_in_sheet hσ
  exact ⟨b, Finset.mem_filter.mpr ⟨hσ, 1, (parabolic Q.cs ↑L).one_mem, by simpa using hb⟩⟩

theorem inBlock_of_same {Q : CoxFactor} {L : Finset Q.B} {a b : Q.G}
    (h : a * b⁻¹ ∈ parabolic Q.cs (↑L)) {σ} (hs : InBlock Q L a σ) : InBlock Q L b σ := by
  obtain ⟨g, hg, hs⟩ := hs
  refine ⟨g * (a * b⁻¹), (parabolic Q.cs ↑L).mul_mem hg h, ?_⟩
  simpa [mul_assoc] using hs

open Classical in
noncomputable def stage (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (n : ℕ) :=
  (piece Q (some F) u δ).filter fun σ => ∃ b, tb b < n ∧ InBlock Q L b σ

theorem stage_zero (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) : stage Q F u δ L tb 0 = ∅ := by
  classical
  simp [stage]

theorem stage_covers (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) : ∃ n, stage Q F u δ L tb n = piece Q (some F) u δ := by
  classical
  letI := Fintype.ofFinite Q.G
  refine ⟨Finset.univ.sup tb + 1, ?_⟩
  ext σ
  simp only [stage, Finset.mem_filter, and_iff_left_iff_imp]
  intro hs
  obtain ⟨b, hb⟩ := face_in_block L hs
  exact ⟨b, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b)), (Finset.mem_filter.mp hb).2⟩

theorem stage_succ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb) (b : Q.G) :
    stage Q F u δ L tb (tb b + 1) = Kbefore Q F u δ L tb b ∪ Ublk Q F u δ L b := by
  classical
  ext σ
  simp only [stage, Kbefore, Ublk, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hs, a, hlt, ha⟩
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt)) with h | h
    · exact Or.inl ⟨hs, a, h, ha⟩
    · exact Or.inr ⟨hs, inBlock_of_same ((ht.1 b a).mp h.symm) ha⟩
  · rintro (⟨hs, a, h, ha⟩ | ⟨hs, hb⟩)
    · exact ⟨hs, a, Nat.lt_succ_of_lt h, ha⟩
    · exact ⟨hs, b, Nat.lt_succ_self _, hb⟩

theorem stage_excision (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb) (b : Q.G) :
    stage Q F u δ L tb (tb b + 1) \ stage Q F u δ L tb (tb b) =
      Ublk Q F u δ L b \ Oblk Q F u δ L tb b := by
  classical
  rw [stage_succ Q F u δ L tb ht b]
  change (_ ∪ _) \ Kbefore Q F u δ L tb b = _
  ext σ
  simp only [Oblk, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  tauto

theorem kap_congr {Q : CoxFactor} {L : Finset Q.B} {a b : Q.G}
    (h : a*b⁻¹ ∈ parabolic Q.cs ↑L) : kap Q L a = kap Q L b := by
  let P := parabolic Q.cs ↑L
  have incl (x y : Q.G) (hxy : x*y⁻¹ ∈ P) (n : ℕ)
      (hn : ∃ g ∈ P, Q.cs.length (g*x*cw Q) = n) :
      ∃ g ∈ P, Q.cs.length (g*y*cw Q) = n := by
    obtain ⟨g, hg, hn⟩ := hn
    exact ⟨g*(x*y⁻¹), P.mul_mem hg hxy, by simpa [mul_assoc] using hn⟩
  unfold kap
  congr 1
  ext n
  exact ⟨incl a b h n, incl b a (by simpa using P.inv_mem h) n⟩

theorem blockMin_exists (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) :
    ∃ z, IsBlockMin Q L b z := by
  let s : Set ℕ := {n | ∃ g ∈ parabolic Q.cs ↑L, Q.cs.length (g*b*cw Q) = n}
  have hn : s.Nonempty := ⟨_, 1, (parabolic Q.cs ↑L).one_mem, rfl⟩
  obtain ⟨g, hg, hlen⟩ := Nat.sInf_mem hn
  exact ⟨g*b*cw Q, ⟨g, hg, rfl⟩, hlen⟩

theorem blockOrder_exists (Q : CoxFactor) (L : Finset Q.B) : ∃ tb, IsBlockOrder Q L tb := by
  classical
  letI := Fintype.ofFinite Q.G
  let P := parabolic Q.cs ↑L
  let C (b : Q.G) := Finset.univ.filter fun a : Q.G => a * b⁻¹ ∈ P
  have heq (a b : Q.G) : C a = C b ↔ b*a⁻¹ ∈ P := by
    have mem (a b : Q.G) : a ∈ C b ↔ a*b⁻¹ ∈ P := by simp [C]
    have sub (a b : Q.G) (h : a*b⁻¹ ∈ P) : C a ⊆ C b := by
      intro x hx
      apply (mem _ _).mpr
      simpa [mul_assoc] using P.mul_mem ((mem _ _).mp hx) h
    constructor
    · intro hab
      apply (mem b a).mp
      rw [hab, mem]
      simp
    · intro h
      exact Finset.Subset.antisymm (sub a b (by simpa using P.inv_mem h)) (sub b a h)
  let m := Fintype.card (Finset Q.G)
  let e := Fintype.equivFin (Finset Q.G)
  let tb (b : Q.G) := kap Q L b * m + (e (C b)).val
  have hlt (a b : Q.G) (h : kap Q L a < kap Q L b) : tb a < tb b := by
    change _ * m + (e (C a)).val < _ * m + (e (C b)).val
    calc
      _ < kap Q L a * m + m := Nat.add_lt_add_left (e (C a)).isLt _
      _ = (kap Q L a + 1) * m := by simp [Nat.add_mul]
      _ ≤ kap Q L b * m := Nat.mul_le_mul_right m h
      _ ≤ _ := Nat.le_add_right _ _
  refine ⟨tb, ?_, hlt⟩
  intro a b
  constructor
  · intro ht
    have hk : kap Q L a = kap Q L b := by
      rcases lt_trichotomy (kap Q L a) (kap Q L b) with h | h | h
      · exact False.elim ((hlt a b h).ne ht)
      · exact h
      · exact False.elim ((hlt b a h).ne ht.symm)
    change kap Q L a*m + _ = kap Q L b*m + _ at ht
    rw [hk] at ht
    exact (heq a b).mp (e.injective (Fin.ext (Nat.add_left_cancel ht)))
  · intro h
    have hc := (heq a b).mpr h
    have hk := kap_congr (Q := Q) (L := L) h
    simp only [tb, hc, hk]

theorem stage_gap (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (n : ℕ) (h : ∀ b, tb b ≠ n) :
    stage Q F u δ L tb (n+1) = stage Q F u δ L tb n := by
  classical
  ext σ
  simp only [stage, Finset.mem_filter]
  apply and_congr_right'
  constructor
  · rintro ⟨b, hb, hs⟩
    exact ⟨b, lt_of_le_of_ne (Nat.le_of_lt_succ hb) (h b), hs⟩
  · rintro ⟨b, hb, hs⟩
    exact ⟨b, Nat.lt_succ_of_lt hb, hs⟩

theorem stage_mono (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) {n m : ℕ} (h : n ≤ m) :
    stage Q F u δ L tb n ⊆ stage Q F u δ L tb m := by
  classical
  intro σ hs
  obtain ⟨hσ, b, hb, hi⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hσ, b, lt_of_lt_of_le hb h, hi⟩

theorem stage_complex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (n : ℕ)
    (hK : IsComplex (piece Q (some F) u δ)) (hne : (stage Q F u δ L tb n).Nonempty) :
    IsComplex (stage Q F u δ L tb n) := by
  classical
  have down : ∀ σ ∈ stage Q F u δ L tb n, ∀ τ, τ ⊆ σ → τ ∈ stage Q F u δ L tb n := by
    intro σ hs τ hsub
    obtain ⟨hσ, b, hb, g, hg, hs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr
      ⟨hK.2 _ hσ _ hsub, b, hb, g, hg, fun A hA => hs A (hsub hA)⟩
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨down σ hσ _ (Finset.empty_subset _), down⟩

theorem empty_homology {V : Type} [LinearOrder V] (n : ℤ) :
    Subsingleton (homology (∅ : Finset (Finset V)) n) := by
  classical
  haveI : IsEmpty (faces (∅ : Finset (Finset V)) n) := ⟨by
    rintro ⟨s, hs⟩
    simpa [faces] using hs⟩
  infer_instance

theorem piece_complex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem block_down {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {b : Q.G} {f t : Finset (AtomOf (CPFVtx Q.B))}
    (hf : f ∈ Ublk Q F u δ L b) (ht : t ⊆ f) : t ∈ Ublk Q F u δ L b := by
  classical
  obtain ⟨hk, g, hg, hs⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨(piece_complex Q F u δ).2 _ hk _ ht,
    g, hg, fun A hA => hs A (ht hA)⟩

section Cone

variable {V : Type} [LinearOrder V]

def Down (K : Finset (Finset V)) : Prop :=
  ∀ f ∈ K, ∀ t, t ⊆ f → t ∈ K

end Cone

theorem old_of_vertical_steps {V : Type} [DecidableEq V] {A R : Finset V}
    {M O : Finset (Finset V)} (hO : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O)
    (hdesc : ∀ a ⊆ A, ∀ t ∈ M, ¬ R ⊆ a → a ∪ t ∈ O)
    (hasc : ∀ a ⊆ A, ∀ t ∈ M, ∀ v ∈ A, v ∉ R → a ∪ t ∈ O → insert v a ∪ t ∈ O)
    {a t : Finset V} (ha : a ⊆ A) (ht : t ∈ M) :
    a ∪ t ∈ O ↔ ¬R ⊆ a ∨ A ∪ t ∈ O := by
  classical
  constructor
  · intro ho
    by_cases hR : R ⊆ a
    · right
      have add (b : Finset V) (hb : b ⊆ A \ a) : (b ∪ a) ∪ t ∈ O := by
        induction b using Finset.induction_on with
        | empty => simpa using ho
        | @insert v b hv ih =>
          have hsub : b ⊆ A \ a := (Finset.subset_insert _ _).trans hb
          have hm := Finset.mem_sdiff.mp (hb (Finset.mem_insert_self ..))
          have hi := hasc (b ∪ a) (Finset.union_subset (hsub.trans Finset.sdiff_subset) ha) t ht v hm.1
            (fun hx => hm.2 (hR hx)) (ih hsub)
          simpa only [Finset.insert_union] using hi
      have eqA : (A \ a) ∪ a = A := Finset.sdiff_union_of_subset ha
      simpa only [eqA] using add (A \ a) Finset.Subset.rfl
    · exact Or.inl hR
  · rintro (h | h)
    · exact hdesc a ha t ht h
    · exact hO _ h _ (Finset.union_subset_union ha Finset.Subset.rfl)

theorem before_down (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) : Down (Kbefore Q F u δ L tb b) := by
  classical
  intro s hs t ht
  obtain ⟨hk, b', hlt, g, hg, hsheet⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(piece_complex Q F u δ).2 _ hk _ ht, b', hlt, g, hg,
    fun a ha => hsheet a (ht ha)⟩

section Sheets

variable (Q : CoxFactor)

theorem grp_mul (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a*b) x = grp Q a (grp Q b x) := by simp [grp, Module.End.mul_apply]

@[simp] theorem grp_one (x : Q.B →₀ ℝ) : grp Q 1 x = x := by simp [grp]

@[simp] theorem pLin_id (u : Q.G) (x : Q.B →₀ ℝ) : pLin Q u 1 x = grp Q u x := by
  change grp Q u (Finsupp.mapDomain id x) = grp Q u x
  simp

@[simp] theorem dact_id (x : CPFVtx Q.B) : dact 1 x = x := by
  cases x with
  | mk r p =>
    change CPFVtx.mk (Finsupp.mapDomain id r) (Finsupp.mapDomain id p) = _
    simp

theorem fix_parabolic {L : Finset Q.B} {u : Q.G} (hn : IsNF Q L u 1) {x : Q.B →₀ ℝ}
    (hx : grp Q u x = x) (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) : grp Q g x = x := by
  have hs := ((hn.2.2 x).mp (by simpa only [pLin_id] using hx)).1
  change g ∈ Subgroup.closure (Q.cs.simple '' (L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact hs i hi
  | one => simp
  | mul a b _ _ ha hb => rw [grp_mul, hb, ha]
  | inv a _ ha =>
    have h := congrArg (grp Q a⁻¹) ha
    simpa [← grp_mul] using h.symm

theorem fx_fix_N (F : F16.Refl) (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (k : Q.B) (hk : InJ Q F k) (hr : x.root = -simpleRoot k) : Fx Q.chi F x = x := by
  classical
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    change Sx Q.chi x = x
    rw [F44.SLift.slift Q.cs Q.chi x hx, ite_eq_left ⟨k, hk, hr⟩]
    exact congrArg (fun a => CPFVtx.mk a x.pt)
      (by rw [hr, F44.Vert.sphi_white Q.chi hk] : Sphi Q.chi x.root = x.root)
  | SR =>
    change Q.chi.colour k = true at hk
    change SRx Q.chi x = x
    rw [(F44.RLift.rlift Q.cs Q.chi (F44.levels_L1 Q) x hx).2, ite_eq_left ⟨k, hk, hr⟩]
    exact congrArg (fun a => CPFVtx.mk a x.pt)
      (by rw [hr, F44.Vert.srphi_neg_black Q.chi hk] : Sphi Q.chi (Rphi Q.chi x.root) = x.root)

theorem point_of_atom_face {F : F16.Refl} {u : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ piece Q (some F) u 1) {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ σ)
    {x : CPFVtx Q.B} (hx : x ∈ A.val) : x ∈ verts (cpf Q.cs Q.chi) := by
  classical
  have hface := (Finset.mem_filter.mp hσ).2
  have hmem : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hface, hmem⟩,
    (F16.cpf_isComplex Q.cs Q.chi).2 _ hface _ (Finset.singleton_subset_iff.mpr hmem)⟩

theorem on_atom {F : F16.Refl} {u : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ piece Q (some F) u 1) {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ σ)
    {x : CPFVtx Q.B} (hx : x ∈ A.val) : pieceT Q (some F) u 1 x ∈ A.val := by
  classical
  have hmap := (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1) hA
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hmap
  have he := (Finset.mem_filter.mp ha).2.2.1
  change pieceT Q (some F) u 1 x ∈ a
  rw [← he]
  exact Finset.mem_image_of_mem _ hx

theorem shared_N {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (A : AtomOf (CPFVtx Q.B)) (hA : A ∈ Ablk Q F u 1 L b)
    (x : CPFVtx Q.B) (hx : x ∈ A.val) (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) :
    x.pt = grp Q (g*b) (xv Q.chi x.root) := by
  classical
  obtain ⟨hs, hN⟩ := Finset.mem_filter.mp hA
  obtain ⟨s, hs, ha⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨hK, a, hpa, hsh⟩ := Finset.mem_filter.mp hs
  obtain ⟨k, hk, hr⟩ := hN.2 x hx
  have hv := point_of_atom_face Q hK ha hx
  have hfx := fx_fix_N Q F x hv k hk hr
  have hT : pieceT Q (some F) u 1 x = act Q.cs u x := by
    simpa [pieceT, FxO, hfx] using (F44.jvtgt Q F).2.1 u x hv
  have hact := on_atom Q hK ha hx
  rw [hT] at hact
  have hpt := hsh A ha x hx
  have hpt' := hsh A ha _ hact
  have hf : grp Q u x.pt = x.pt := hpt'.trans hpt.symm
  have hi := fix_parabolic Q hn hf a⁻¹ ((parabolic Q.cs ↑L).inv_mem hpa)
  have eqb : grp Q b (xv Q.chi x.root) = x.pt := by
    calc
      _ = grp Q a⁻¹ (grp Q (a*b) (xv Q.chi x.root)) := by simp [← grp_mul]
      _ = x.pt := by rw [← hpt, hi]
  rw [grp_mul, eqb, fix_parabolic Q hn hf g hg]

end Sheets

section Labels

variable (Q : CoxFactor)

noncomputable def labels (σ : Finset (AtomOf (CPFVtx Q.B))) : Finset (Q.B →₀ ℝ) :=
  (σ.biUnion AtomOf.val).image CPFVtx.root

theorem mem_labels {σ : Finset (AtomOf (CPFVtx Q.B))} {a : Q.B →₀ ℝ} :
    a ∈ labels Q σ ↔ ∃ A ∈ σ, ∃ x ∈ A.val, x.root = a := by
  classical
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨A, hA, x, hx, rfl⟩
  · rintro ⟨A, hA, x, hx, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨A, hA, hx⟩)

theorem labels_piece {F : F16.Refl} {u : Q.G} {σ} (h : σ ∈ piece Q (some F) u 1) :
    labels Q σ ∈ gammaC Q.chi := by
  classical
  have hm := (Finset.mem_filter.mp h).2
  obtain ⟨⟨f, g⟩, hg, he⟩ := Finset.mem_image.mp hm
  rw [labels, ← he, Finset.image_image]
  simpa [Function.comp_def] using (Finset.mem_product.mp hg).1

theorem union_labels (a b : Finset (AtomOf (CPFVtx Q.B))) :
    labels Q (a ∪ b) = labels Q a ∪ labels Q b := by
  classical
  ext x
  simp only [Finset.mem_union, mem_labels]
  constructor
  · rintro ⟨A, ha | hb, y, hy, rfl⟩
    · exact Or.inl ⟨A, ha, y, hy, rfl⟩
    · exact Or.inr ⟨A, hb, y, hy, rfl⟩
  · rintro (⟨A, ha, y, hy, rfl⟩ | ⟨A, hb, y, hy, rfl⟩)
    · exact ⟨A, Or.inl ha, y, hy, rfl⟩
    · exact ⟨A, Or.inr hb, y, hy, rfl⟩

theorem labels_N {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} {r : Q.B →₀ ℝ}
    (h : r ∈ labels Q (Ablk Q F u 1 L b)) : ∃ k, InJ Q F k ∧ r = -simpleRoot k := by
  classical
  obtain ⟨A, hA, x, hx, rfl⟩ := (mem_labels Q).mp h
  exact (Finset.mem_filter.mp hA).2.2 x hx

theorem labels_N_face {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} :
    labels Q (Ablk Q F u 1 L b) ∈ gammaC Q.chi := by
  apply (F16.CpfApi.mem_gammaC_iff ..).mpr
  constructor
  · intro a ha
    obtain ⟨k, _, rfl⟩ := labels_N Q ha
    exact (F16.mem_aPos Q.cs _).mpr (Or.inr ⟨k, rfl⟩)
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := labels_N Q ha
    obtain ⟨j, _, rfl⟩ := labels_N Q hb
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact ⟨0, i, rfl, F44.JvS.neg_simpleRoot_apply_ne hij⟩

theorem cpf_of_labels_sheet {σ : Finset (AtomOf (CPFVtx Q.B))} {g : Q.G}
    (hl : labels Q σ ∈ gammaC Q.chi) (hsh : InSheet Q g σ) :
    σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
  classical
  letI := Fintype.ofFinite Q.G
  refine Finset.mem_image.mpr ⟨(labels Q σ, g), Finset.mem_product.mpr ⟨hl, Finset.mem_univ _⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨A, hA, y, hy, rfl⟩ := (mem_labels Q).mp ha
    have he := hsh A hA y hy
    obtain ⟨r,p⟩ := y
    change p = grp Q g (xv Q.chi r) at he
    change CPFVtx.mk r (grp Q g (xv Q.chi r)) ∈ σ.biUnion AtomOf.val
    rw [← he]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hy⟩
  · intro hx
    obtain ⟨A, hA, hAx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_image.mpr ⟨x.root, (mem_labels Q).mpr ⟨A, hA, x, hAx, rfl⟩, ?_⟩
    cases x with
    | mk r p => exact congrArg (CPFVtx.mk r) (hsh A hA _ hAx).symm

theorem full_of_cross_compat {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (t : Finset (AtomOf (CPFVtx Q.B))) (ht : t ∈ Mblk Q F u 1 L b)
    (hcross : ∀ a ∈ labels Q (Ablk Q F u 1 L b), ∀ r ∈ labels Q t, a ≠ r →
      Compat Q.chi a r ∧ Compat Q.chi r a) : Ablk Q F u 1 L b ∪ t ∈ Ublk Q F u 1 L b := by
  classical
  let A := Ablk Q F u 1 L b
  have hU := (Finset.mem_filter.mp ht).1
  obtain ⟨hK, g, hg, hsh⟩ := Finset.mem_filter.mp hU
  have hs : InSheet Q (g*b) (A ∪ t) := by
    intro a ha x hx
    rcases Finset.mem_union.mp ha with ha | ha
    · exact shared_N Q hn a ha x hx g hg
    · exact hsh a ha x hx
  have hN := (F16.CpfApi.mem_gammaC_iff ..).mp (labels_N_face (Q := Q) (F := F) (u := u) (b := b) (L := L))
  have hB := (F16.CpfApi.mem_gammaC_iff ..).mp (labels_piece Q hK)
  have hLab : labels Q (A ∪ t) ∈ gammaC Q.chi := by
    rw [union_labels]
    apply (F16.CpfApi.mem_gammaC_iff ..).mpr
    refine ⟨Finset.union_subset hN.1 hB.1, ?_⟩
    intro a ha r hr hne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hr with hr | hr
    · exact hN.2 a ha r hr hne
    · exact (hcross a ha r hr hne).1
    · exact (hcross r hr a ha hne.symm).2
    · exact hB.2 a ha r hr hne
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
    cpf_of_labels_sheet Q hLab hs⟩, g, hg, hs⟩
  intro a ha
  rcases Finset.mem_union.mp ha with hn | ht
  · obtain ⟨f, hf, ha⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hn).1
    exact (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1) ha
  · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1) ht

theorem singleton_of_N_label {Q : CoxFactor} {F : F16.Refl} {u g : Q.G}
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1) (hs : InSheet Q g σ)
    {A : AtomOf (CPFVtx Q.B)} (ha : A ∈ σ) {x : CPFVtx Q.B} (hx : x ∈ A.val)
    {k : Q.B} (hk : InJ Q F k) (hr : x.root = -simpleRoot k) : {x} = A.val := by
  classical
  have hv := point_of_atom_face Q hσ ha hx
  have hef := fx_fix_N Q F x hv k hk hr
  have hT : pieceT Q (some F) u 1 x = act Q.cs u x := by
    simpa [pieceT, FxO, hef] using (F44.jvtgt Q F).2.1 u x hv
  have hmem := on_atom Q hσ ha hx
  rw [hT] at hmem
  have hp := (hs A ha (act Q.cs u x) hmem).trans (hs A ha x hx).symm
  have hfixed : pieceT Q (some F) u 1 x = x := by
    rw [hT]
    cases x
    exact congrArg (CPFVtx.mk _) hp
  have hatom := (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1) ha
  obtain ⟨a, hAtom, rfl⟩ := Finset.mem_map.mp hatom
  exact (Finset.mem_filter.mp hAtom).2.2.2 {x} (Finset.mem_filter.mp hv).2
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _) (by simp [hfixed])

theorem root_of_Nfree {Q : CoxFactor} {F : F16.Refl} {u b : Q.G} {L : Finset Q.B}
    {t : Finset (AtomOf (CPFVtx Q.B))} (ht : t ∈ Mblk Q F u 1 L b)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ t) {x : CPFVtx Q.B} (hx : x ∈ A.val)
    {k : Q.B} (hk : InJ Q F k) : x.root ≠ -simpleRoot k := by
  classical
  intro hr
  obtain ⟨hu, hfree⟩ := Finset.mem_filter.mp ht
  obtain ⟨hK, g, _, hs⟩ := Finset.mem_filter.mp hu
  have he := singleton_of_N_label hK hs hA hx hk hr
  apply hfree A hA
  refine ⟨⟨x, hx⟩, ?_⟩
  intro y hy
  rw [← he] at hy
  simpa only [Finset.mem_singleton.mp hy] using (show ∃ j, InJ Q F j ∧ x.root = -simpleRoot j from ⟨k, hk, hr⟩)

end Labels

section Compatibility

variable (Q : CoxFactor)

noncomputable def qAct (F : F16.Refl) : Q.G :=
  match F with
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

theorem qAct_sq (F : F16.Refl) : qAct Q F * qAct Q F = 1 := by
  cases F with
  | S => exact F44.Bridge.prod_mul_self Q.cs Q.chi false
  | SR => exact F44.JvSR.cwcbcw_mul_self Q.cs Q.chi

theorem sphi_nonN {a : Q.B →₀ ℝ}
    (h : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) :
    xv Q.chi (Sphi Q.chi a) = -grp Q (Q.chi.prod false) (xv Q.chi a) := by
  by_cases hb : ∃ i, Q.chi.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
  · obtain ⟨i, hi, ha⟩ := hb
    have hz : ∀ j, Q.chi.colour j = false → a j = 0 := by
      intro j hj
      have hji : j ≠ i := fun hh => Bool.false_ne_true (hj.symm.trans (hh ▸ hi))
      rcases ha with rfl | rfl
      · exact F44.JvS.simpleRoot_apply_ne hji
      · exact F44.JvS.neg_simpleRoot_apply_ne hji
    have hs : Sphi Q.chi a = -a := by
      rcases ha with rfl | rfl
      · exact F44.Vert.sphi_black_pos Q.chi hi
      · rw [F44.Vert.sphi_black_neg Q.chi hi, neg_neg]
    rw [hs, F44.Orth.xv_neg]
    exact congrArg Neg.neg (F44.Orth.cw_fix Q.cs Q.chi a hz).symm
  · rw [F44.Vert.sphi_other Q.chi h hb]
    exact (F44.Bridge.x_comm Q.cs Q.chi a).1

theorem fx_nonN (F : F16.Refl) {x : CPFVtx Q.B} (hv : x ∈ verts (cpf Q.cs Q.chi))
    (h : ¬ ∃ i, InJ Q F i ∧ x.root = -simpleRoot i) :
    (Fx Q.chi F x).pt = -x.pt ∧
      xv Q.chi (Fx Q.chi F x).root = -grp Q (qAct Q F) (xv Q.chi x.root) := by
  cases F with
  | S =>
    change ¬ ∃ i, Q.chi.colour i = false ∧ x.root = -simpleRoot i at h
    change (Sx Q.chi x).pt = _ ∧ xv Q.chi (Sx Q.chi x).root = _
    rw [F44.SLift.slift Q.cs Q.chi x hv, ite_eq_right h]
    exact ⟨rfl, sphi_nonN Q h⟩
  | SR =>
    change ¬ ∃ i, Q.chi.colour i = true ∧ x.root = -simpleRoot i at h
    change (SRx Q.chi x).pt = _ ∧ xv Q.chi (SRx Q.chi x).root = _
    rw [(F44.RLift.rlift Q.cs Q.chi (F44.levels_L1 Q) x hv).2, ite_eq_right h]
    refine ⟨rfl, ?_⟩
    change xv Q.chi (Sphi Q.chi (Rphi Q.chi x.root)) = _
    rw [F44.Vert.srphi_other Q.cs Q.chi ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hv).1 h]
    exact (F44.Bridge.x_comm Q.cs Q.chi x.root).2

theorem coefficient_eq_zero (F : F16.Refl) (k : Q.B) (hk : InJ Q F k) (r : Q.B →₀ ℝ)
    (h : F16.CoxeterMatrix.geometricForm Q.M
        (grp Q (qAct Q F) (xv Q.chi (-simpleRoot k))) (xv Q.chi r) =
      F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi (-simpleRoot k)) (xv Q.chi r)) : r k = 0 := by
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    unfold qAct grp at h
    rw [F44.Orth.cw_xv_neg_white Q.cs Q.chi hk, map_add, LinearMap.add_apply,
      (F44.Orth.orth Q.cs Q.chi r).1 k hk] at h
    linarith
  | SR =>
    change Q.chi.colour k = true at hk
    unfold qAct grp at h
    rw [F44.Orth.cwcbcw_xv_neg_black Q.cs Q.chi hk, map_add, LinearMap.add_apply,
      (F44.Orth.orth Q.cs Q.chi r).2 k hk] at h
    linarith

theorem same_pairing (g u q : Q.G) (hq : q*q = 1) (v x : Q.B →₀ ℝ)
    (hfix : grp Q u (grp Q g v) = grp Q g v)
    (hx : grp Q u (grp Q g x) = grp Q g (grp Q q x)) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q q v) x =
      F16.CoxeterMatrix.geometricForm Q.M v x := by
  let P := F16.CoxeterMatrix.geometricForm Q.M
  have hi (a : Q.G) (p t : Q.B →₀ ℝ) : P (grp Q a p) (grp Q a t) = P p t :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs a p t
  calc
    P (grp Q q v) x = P v (grp Q q x) := F44.Orth.form_selfAdj Q.cs hq v x
    _ = P (grp Q g v) (grp Q g (grp Q q x)) := (hi g _ _).symm
    _ = P (grp Q u (grp Q g v)) (grp Q u (grp Q g x)) := by rw [hfix, hx]
    _ = P (grp Q g v) (grp Q g x) := hi u _ _
    _ = P v x := hi g _ _

theorem cross_zero {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ Ablk Q F u 1 L b) {v : CPFVtx Q.B}
    (hv : v ∈ A.val) {k : Q.B} (hk : InJ Q F k) (hvk : v.root = -simpleRoot k)
    {t : Finset (AtomOf (CPFVtx Q.B))} (ht : t ∈ Mblk Q F u 1 L b)
    {D : AtomOf (CPFVtx Q.B)} (hD : D ∈ t) {x : CPFVtx Q.B} (hx : x ∈ D.val) :
    x.root k = 0 := by
  classical
  obtain ⟨htK, g, hg, hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  have hxV := point_of_atom_face Q htK hD hx
  have hN : ¬ ∃ i, InJ Q F i ∧ x.root = -simpleRoot i := by
    rintro ⟨i, hi, hr⟩
    exact root_of_Nfree ht hD hx hi hr
  obtain ⟨hpt, hroot⟩ := fx_nonN Q F hxV hN
  have hComm : pieceT Q (some F) u 1 x = act Q.cs u (Fx Q.chi F x) := by
    simpa [pieceT, FxO] using (F44.jvtgt Q F).2.1 u x hxV
  have ho := on_atom Q htK hD hx
  rw [hComm] at ho
  have he := hs D hD _ ho
  change grp Q u (Fx Q.chi F x).pt = grp Q (g*b) (xv Q.chi (Fx Q.chi F x).root) at he
  rw [hpt, hroot, map_neg, map_neg, neg_inj] at he
  have hu : grp Q u (grp Q (g*b) (xv Q.chi x.root)) = grp Q (g*b) (grp Q (qAct Q F) (xv Q.chi x.root)) := by
    rw [← hs D hD x hx]
    exact he
  have hvfix : grp Q u (grp Q (g*b) (xv Q.chi (-simpleRoot k))) =
      grp Q (g*b) (xv Q.chi (-simpleRoot k)) := by
    rw [← hvk, ← grp_mul, ← mul_assoc]
    exact (shared_N Q hn A hA v hv (u*g) ((parabolic Q.cs ↑L).mul_mem hn.2.1 hg)).symm.trans
      (shared_N Q hn A hA v hv g hg)
  exact coefficient_eq_zero Q F k hk x.root
    (same_pairing Q (g*b) u _ (qAct_sq Q F) _ _ hvfix hu)

theorem full_faces {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (t : Finset (AtomOf (CPFVtx Q.B))) (ht : t ∈ Mblk Q F u 1 L b) :
    Ablk Q F u 1 L b ∪ t ∈ Ublk Q F u 1 L b := by
  classical
  apply full_of_cross_compat Q hn t ht
  intro a ha r hr hne
  obtain ⟨A, hA, v, hv, rfl⟩ := (mem_labels Q).mp ha
  obtain ⟨k, hk, hvr⟩ := (Finset.mem_filter.mp hA).2.2 v hv
  obtain ⟨D, hD, x, hx, rfl⟩ := (mem_labels Q).mp hr
  have hc : Compat Q.chi v.root x.root := by
    exact ⟨0, k, hvr, cross_zero Q hn hA hv hk hvr ht hD hx⟩
  have hva : v.root ∈ aPos Q.cs := (F44.Bridge.mem_aPos Q.cs _).mpr (Or.inr ⟨k, hvr⟩)
  obtain ⟨hK, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  have hxa := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp (point_of_atom_face Q hK hD hx)).1
  exact ⟨hc, (F44.Bridge.compat_symm Q.cs Q.irr Q.chi hva hxa hne).mp hc⟩

end Compatibility

theorem old_iff_stabilizing_sheet {Q : CoxFactor} {F : F16.Refl} {u b : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {tb : Q.G → ℕ} (ht : IsBlockOrder Q L tb)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u δ L b) :
    σ ∈ Oblk Q F u δ L tb b ↔ ∃ t : Q.G, tb (b*t) < tb b ∧
      ∀ A ∈ σ, ∀ x ∈ A.val, grp Q t (xv Q.chi x.root) = xv Q.chi x.root := by
  classical
  obtain ⟨hσ, a, ha, hsheet⟩ := Finset.mem_filter.mp hs
  constructor
  · intro ho
    obtain ⟨_, b', hlt, c, hc, hcsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ho).2
    let t := (a*b)⁻¹ * (c*b')
    have he : (b*t)*b'⁻¹ = a⁻¹*c := by dsimp [t]; group
    have ht' : tb b' = tb (b*t) := (ht.1 _ _).mpr (he ▸
      (parabolic Q.cs ↑L).mul_mem ((parabolic Q.cs ↑L).inv_mem ha) hc)
    refine ⟨t, ht' ▸ hlt, ?_⟩
    intro A hA x hx
    have heq := (hcsh A hA x hx).symm.trans (hsheet A hA x hx)
    change grp Q ((a*b)⁻¹*(c*b')) _ = _
    rw [grp_mul, heq, ← grp_mul, inv_mul_cancel, grp_one]
  · rintro ⟨t, hlt, hfix⟩
    have hsheet' : InSheet Q (a*(b*t)) σ := by
      intro A hA x hx
      rw [← mul_assoc, grp_mul Q (a*b) t, hfix A hA x hx]
      exact hsheet A hA x hx
    exact Finset.mem_filter.mpr ⟨hs, Finset.mem_filter.mpr ⟨hσ, b*t, hlt, a, ha, hsheet'⟩⟩

theorem old_of_shorter_sheet {Q : CoxFactor} {F : F16.Refl} {u b z : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {tb : Q.G → ℕ} (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u δ L b) (t : Q.G)
    (hlen : Q.cs.length (z*t) < Q.cs.length z)
    (hfix : ∀ A ∈ σ, ∀ x ∈ A.val, grp Q (cw Q * t * (cw Q)⁻¹) (xv Q.chi x.root) = xv Q.chi x.root) :
    σ ∈ Oblk Q F u δ L tb b := by
  classical
  obtain ⟨⟨g, hg, hzg⟩, hmin⟩ := hz
  let t' := cw Q*t*(cw Q)⁻¹
  have hk : kap Q L (b*t') ≤ Q.cs.length (z*t) := by
    apply Nat.sInf_le
    refine ⟨g, hg, ?_⟩
    congr 1
    dsimp [t']
    rw [hzg]
    group
  exact (old_iff_stabilizing_sheet ht hs).mpr ⟨t', ht.2 _ _ (hk.trans_lt (hlen.trans_eq hmin)), hfix⟩

theorem frame_simple_fixes {Q : CoxFactor} {k : Q.B} (r : Q.B →₀ ℝ) (hr : r k = 0) :
    grp Q (cw Q * Q.cs.simple k * (cw Q)⁻¹) (xv Q.chi r) = xv Q.chi r := by
  cases hk : Q.chi.colour k with
  | true =>
    have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self Q.cs Q.chi false)
    rw [hc]
    exact F44.Orth.conj_fix_black Q.cs Q.chi r hk hr
  | false =>
    let p := xv Q.chi (-simpleRoot k)
    have h : grp Q (cw Q) p = p + simpleRoot k := F44.Orth.cw_xv_neg_white Q.cs Q.chi hk
    have hd : grp Q (cw Q) (grp Q (cw Q) p) = p := by
      rw [← grp_mul, show cw Q * cw Q = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false, grp_one]
    have h' := congrArg (grp Q (cw Q)) h
    rw [hd, map_add, h] at h'
    have hs : grp Q (cw Q) (simpleRoot k) = -simpleRoot k := by
      calc
        _ = (p + simpleRoot k + grp Q (cw Q) (simpleRoot k)) - p - simpleRoot k := by abel
        _ = _ := by rw [← h']; abel
    unfold grp
    rw [F16.Glue.geometricRepresentation_conj_apply]
    change _ - (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) (simpleRoot k)) _) •
      grp Q (cw Q) (simpleRoot k) = _
    rw [hs, map_neg, LinearMap.neg_apply, (F44.Orth.orth Q.cs Q.chi r).1 k hk, hr]
    simp

theorem missing_descent_old {Q : CoxFactor} {F : F16.Refl} {u b z : Q.G}
    {L : Finset Q.B} {tb : Q.G → ℕ} (hn : IsNF Q L u 1) (htb : IsBlockOrder Q L tb)
    (hz : IsBlockMin Q L b z) {a t : Finset (AtomOf (CPFVtx Q.B))}
    (ha : a ⊆ Ablk Q F u 1 L b) (ht : t ∈ Mblk Q F u 1 L b) (hR : ¬Rblk Q F u 1 L b z ⊆ a) :
    a ∪ t ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨A, hA, hna⟩ := Finset.not_subset.mp hR
  obtain ⟨hA, k, ⟨v, hv, hvr⟩, hk⟩ := Finset.mem_filter.mp hA
  obtain ⟨j, hj, hjr⟩ := (Finset.mem_filter.mp hA).2.2 v hv
  have he : simpleRoot k = simpleRoot j := neg_injective (hvr.symm.trans hjr)
  have hjk : k = j := F44.Vert.simpleRoot_injective he
  subst j
  have hf := full_faces Q hn t ht
  have hu := block_down hf (Finset.union_subset_union ha Finset.Subset.rfl)
  obtain ⟨hK, g, _, hs⟩ := Finset.mem_filter.mp hf
  have hA' := Finset.mem_union_left t hA
  have hAs := singleton_of_N_label hK hs hA' hv hj hvr
  apply old_of_shorter_sheet htb hz hu (Q.cs.simple k) hk
  intro D hD x hx
  apply frame_simple_fixes
  rcases Finset.mem_union.mp hD with hd | hd
  · obtain ⟨l, hl, hxl⟩ := (Finset.mem_filter.mp (ha hd)).2.2 x hx
    have hkl : k ≠ l := by
      rintro rfl
      have hD' := Finset.mem_union_left t (ha hd)
      have hDs := singleton_of_N_label hK hs hD' hx hl hxl
      have heq := F16.cpf_root_injOn Q.cs Q.chi _ (Finset.mem_filter.mp hK).2 _ (Finset.mem_biUnion.mpr ⟨_, hD', hx⟩)
        _ (Finset.mem_biUnion.mpr ⟨_, hA', hv⟩) (hxl.trans hvr.symm)
      have hval : D.val = A.val := hDs.symm.trans ((congrArg (fun y : CPFVtx Q.B => ({y} : Finset _)) heq).trans hAs)
      have hDA : D = A := by cases D; cases A; congr
      exact hna (hDA ▸ hd)
    rw [hxl]
    exact F44.JvS.neg_simpleRoot_apply_ne hkl
  · exact cross_zero Q hn hA hv hj hvr ht hd hx

theorem frame_weight {Q : CoxFactor} (F : F16.Refl) {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {k : Q.B} (hk : InJ Q F k) :
    ∃ c : ℝ, c ≠ 0 ∧ xv Q.chi (-simpleRoot k) = c • grp Q (cw Q) (ω k) := by
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    exact ⟨1/2, by norm_num, by
      change xv Q.chi (-simpleRoot k) = (1 / 2 : ℝ) •
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k)
      rw [F44.Orth.prod_weight_eq Q.cs Q.chi hω hk]
      exact F49.OptStab.xv_white Q.cs Q.chi ω hω k hk⟩
  | SR =>
    change Q.chi.colour k = true at hk
    refine ⟨-(1/2), by norm_num, ?_⟩
    change xv Q.chi (-simpleRoot k) = (-(1 / 2) : ℝ) •
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k)
    rw [F44.Orth.prod_weight_ne Q.cs Q.chi hω (by rw [hk]; decide : Q.chi.colour k ≠ false)]
    exact F49.OptStab.xv_black Q.cs Q.chi ω hω k hk

section Flats

variable (Q : CoxFactor)

def CAgreement (f : Finset (Q.B →₀ ℝ)) : Prop :=
  ∃ w : Q.G, (∀ a ∈ f, grp Q w (xv Q.chi a) = grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) ∧
    ∀ y, (∀ a ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) a y = 0) → grp Q w y = y

theorem root_agree (a : Q.B →₀ ℝ) (ha : a ∈ roots Q.cs) :
    grp Q (rootRefl Q.cs a) (xv Q.chi a) = grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) := by
  have hh := F44.Bridge.xv_sub Q.cs Q.chi a
  change xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a at hh
  change F16.CoxeterSystem.geometricRepresentation Q.cs (rootRefl Q.cs a) _ = _
  rw [F44.Vert.rootRefl_apply Q.cs ha, F44.Orth.form_xv_self]
  obtain ⟨w, i, hi⟩ := ha
  have hu : (F16.CoxeterMatrix.geometricForm Q.M) a a = 1 := hi ▸ F16.Glue.geometricForm_root_self Q.cs w i
  rw [hu]
  norm_num
  calc
    _ = xv Q.chi a - (xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) :=
      congrArg (fun v => xv Q.chi a - v) hh.symm
    _ = _ := by abel

theorem extend_agreement (f : Finset (Q.B →₀ ℝ)) (a : Q.B →₀ ℝ) (ha : a ∈ roots Q.cs)
    (h : CAgreement Q f)
    (he : (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) r (xv Q.chi a) = 0) ∧ (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) a (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r)) = 0) ∨
      (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) r (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) = 0) ∧ (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) a (xv Q.chi r) = 0)) :
    CAgreement Q (insert a f) := by
  classical
  obtain ⟨w, hw, hfix⟩ := h
  let s := rootRefl Q.cs a
  have hr {y : Q.B →₀ ℝ} (hp : (F16.CoxeterMatrix.geometricForm Q.M) a y = 0) : grp Q s y = y := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (rootRefl Q.cs a) _ = _
    rw [F44.Vert.rootRefl_apply Q.cs ha, hp]
    simp
  rcases he with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · refine ⟨s*w, ?_, ?_⟩
    · intro r h
      rw [grp_mul]
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [hfix _ hleft]
        exact root_agree Q _ ha
      · rw [hw _ h, hr (hright _ h)]
    · intro y h
      rw [grp_mul, hfix _ (fun r hr => h _ (Finset.mem_insert_of_mem hr)), hr (h _ (Finset.mem_insert_self ..))]
  · refine ⟨w*s, ?_, ?_⟩
    · intro r h
      rw [grp_mul]
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [show grp Q s (xv Q.chi r) = _ from root_agree Q _ ha, hfix _ hleft]
      · rw [hr (hright _ h), hw _ h]
    · intro y h
      rw [grp_mul, hr (h _ (Finset.mem_insert_self ..)), hfix _ (fun r hr => h _ (Finset.mem_insert_of_mem hr))]

theorem pairing_mul (g : Q.G) (a b : Q.B →₀ ℝ) : (F16.CoxeterMatrix.geometricForm Q.M) (grp Q g a) (grp Q g b) = (F16.CoxeterMatrix.geometricForm Q.M) a b :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g a b

theorem coeff_cx_black (k : Q.B) (hk : Q.chi.colour k = true) (r : Q.B →₀ ℝ) :
    (F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot k) (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r)) = -r k / 2 := by
  have hc : grp Q (Q.chi.prod true) (simpleRoot k) = -simpleRoot k := by
    rw [grp, F44.Bridge.prod_apply, F49.OptStab.sum_single Q.chi true _ k 1, ite_eq_left hk]
    · module
    · intro i hi
      split_ifs with he
      · subst i
        exact F16.Glue.geometricForm_simpleRoot_self k
      · exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi he (hi.trans hk.symm)
  have hsa (b : Bool) (v w : Q.B →₀ ℝ) :
      F16.CoxeterMatrix.geometricForm Q.M v (grp Q (Q.chi.prod b) w) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.chi.prod b) v) w :=
    (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi b) v w).symm
  rw [grp_mul, hsa, hc, map_neg, LinearMap.neg_apply, hsa]
  have h := (F44.Orth.orth Q.cs Q.chi r).2 k hk
  change F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.chi.prod false) (simpleRoot k)) (xv Q.chi r) = r k / 2 at h
  rw [h]
  ring

theorem extend_negative (f : Finset (Q.B →₀ ℝ)) (i : Q.B) (hf : f ∈ gammaC Q.chi)
    (hi : -simpleRoot i ∈ f) (ht : CAgreement Q (f.erase (-simpleRoot i))) : CAgreement Q f := by
  classical
  let a : Q.B →₀ ℝ := -simpleRoot i
  let E := f.erase a
  have ha := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  have hz (r : Q.B →₀ ℝ) (hr : r ∈ E) : r i = 0 := by
    have he := Finset.mem_erase.mp hr
    exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i r (ha.1 he.2)).mp
      (ha.2 a hi r he.2 he.1.symm)
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have he : insert a E = f := Finset.insert_erase hi
  rw [← he]
  apply extend_agreement Q E a (F44.Vert.mem_roots_of_mem_aPos Q.cs (ha.1 hi)) ht
  cases hc : Q.chi.colour i with
  | false =>
    right
    have hcx : grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = (1/2 : ℝ) • ω i := by
      have hw := F44.Bridge.xv_sub Q.cs Q.chi a
      change xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = -simpleRoot i at hw
      calc
        _ = xv Q.chi a - (xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) := by abel
        _ = _ := by rw [hw, show xv Q.chi a = _ from F49.OptStab.xv_white Q.cs Q.chi ω hω i hc]; module
    constructor
    · intro r hr
      rw [hcx, map_smul, smul_eq_mul, F44.Orth.form_weight hω, hz r hr, mul_zero]
    · intro r hr
      dsimp only [a]
      rw [map_neg, LinearMap.neg_apply, (F44.Orth.orth Q.cs Q.chi r).1 i hc, hz r hr]
      norm_num
  | true =>
    left
    constructor
    · intro r hr
      rw [show xv Q.chi a = _ from F49.OptStab.xv_black Q.cs Q.chi ω hω i hc, map_smul, smul_eq_mul,
        F44.Orth.form_weight hω, hz r hr, mul_zero]
    · intro r hr
      dsimp only [a]
      rw [map_neg, LinearMap.neg_apply, coeff_cx_black Q i hc, hz r hr]
      norm_num

theorem cx_white {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, (F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {i : Q.B} (hi : Q.chi.colour i = false) :
    grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi (simpleRoot i)) = (-(1/2) : ℝ) • ω i := by
  have h := F44.Bridge.xv_sub Q.cs Q.chi (simpleRoot i)
  change xv Q.chi (simpleRoot i) - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi (simpleRoot i)) = simpleRoot i at h
  have hx := F44.Orth.xv_neg Q.cs Q.chi (simpleRoot i)
  rw [F49.OptStab.xv_white Q.cs Q.chi ω hω i hi] at hx
  linear_combination (norm := module) -h + hx

theorem xv_cox_grp (r : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) r) =
      grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r) := F44.Orth.xv_cox Q.cs Q.chi r

theorem extend_white_pos (f : Finset (Q.B →₀ ℝ)) (i : Q.B) (hc : Q.chi.colour i = false)
    (hf : f ∈ gammaC Q.chi) (hi : simpleRoot i ∈ f) (hn : ∀ j, -simpleRoot j ∉ f)
    (ht : CAgreement Q (f.erase (simpleRoot i))) : CAgreement Q f := by
  classical
  let a : Q.B →₀ ℝ := simpleRoot i
  let E := f.erase a
  have hs := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hz (r : Q.B →₀ ℝ) (hr : r ∈ E) : (grp Q (Q.chi.prod true * Q.chi.prod false) r) i = 0 := by
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    by_cases hw : ∃ j, Q.chi.colour j = false ∧ r = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hw
      have hij : i ≠ j := fun he => hne (by rw [← he])
      have hh := (F44.Orth.orth Q.cs Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) (simpleRoot j))).1 i hc
      rw [xv_cox_grp Q, cx_white Q hω hj, map_smul, smul_eq_mul, hω, ite_eq_right hij, mul_zero] at hh
      linarith
    · have hb : ¬ ∃ j, Q.chi.colour j = true ∧ r = -simpleRoot j := by
        rintro ⟨j, _, rfl⟩
        exact hn j hr
      have he := F49.C1Api.rphi_eq_c Q.chi r hw hb
      have hr' := (F44.Bridge.rphi_bijOn Q.cs Q.chi).1 (hs.1 hr)
      have hcompat := (F44.Bridge.compat_rphi Q.cs Q.irr Q.chi (hs.1 hi) (hs.1 hr) hne.symm).mpr
        (hs.2 _ hi _ hr hne.symm)
      rw [F44.Vert.rphi_white Q.chi hc] at hcompat
      exact he ▸ (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ hr').mp hcompat
  have he : insert a E = f := Finset.insert_erase hi
  rw [← he]
  apply extend_agreement Q E a (F16.Glue.simpleRoot_mem_roots Q.cs i) ht
  left
  constructor
  · intro r hr
    rw [← pairing_mul Q (Q.chi.prod true * Q.chi.prod false), cx_white Q hω hc, map_smul, smul_eq_mul, F44.Orth.form_weight hω, hz r hr, mul_zero]
  · intro r hr
    change (F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot i) _ = _
    rw [← xv_cox_grp Q r, (F44.Orth.orth Q.cs Q.chi _).1 i hc, hz r hr]
    norm_num

theorem rotate_back_agreement (f : Finset (Q.B →₀ ℝ))
    (hreg : ∀ a ∈ f, Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a)
    (h : CAgreement Q (f.image (Rphi Q.chi))) : CAgreement Q f := by
  classical
  obtain ⟨w, hw, hy⟩ := h
  refine ⟨(Q.chi.prod true * Q.chi.prod false)⁻¹*w*(Q.chi.prod true * Q.chi.prod false), ?_, ?_⟩
  · intro a ha
    have hh := hw _ (Finset.mem_image_of_mem _ ha)
    rw [hreg a ha, xv_cox_grp Q] at hh
    rw [grp_mul, grp_mul, hh, ← grp_mul, inv_mul_cancel, grp_one]
  · intro y hperp
    have hh : grp Q w (grp Q (Q.chi.prod true * Q.chi.prod false) y) = grp Q (Q.chi.prod true * Q.chi.prod false) y := by
      apply hy
      intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      rw [hreg a ha, pairing_mul, hperp a ha]
    rw [grp_mul, grp_mul, hh, ← grp_mul, inv_mul_cancel, grp_one]

theorem rotated_face (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) : f.image (Rphi Q.chi) ∈ gammaC Q.chi := by
  classical
  obtain ⟨ha, hh⟩ := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  apply (F44.Bridge.mem_gammaC_iff ..).mpr
  constructor
  · intro r hr
    obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp hr
    exact (F44.Bridge.rphi_bijOn Q.cs Q.chi).1 (ha h)
  · intro r hr s hs hne
    obtain ⟨a, h1, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b, h2, rfl⟩ := Finset.mem_image.mp hs
    have hab : a ≠ b := fun e => hne (congrArg _ e)
    exact (F44.Bridge.compat_rphi Q.cs Q.irr Q.chi (ha h1) (ha h2) hab).mpr (hh _ h1 _ h2 hab)

theorem agreement_on_face : ∀ f ∈ gammaC Q.chi, CAgreement Q f := by
  classical
  intro f hf
  generalize hd : f.card = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hem : f = ∅
    · subst f
      exact ⟨1, by simp, by simp⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    obtain ⟨m, i, hit⟩ := (F49.rot_neg Q.cs Q.chi).1 a (((F44.Bridge.mem_gammaC_iff ..).mp hf).1 ha)
    have small (g : Finset (Q.B →₀ ℝ)) (hg : g.card < f.card) (hgf : g ∈ gammaC Q.chi) : CAgreement Q g := by
      exact ih g.card (hg.trans_eq hd) g hgf rfl
    suffices aux : ∀ n (g : Finset (Q.B →₀ ℝ)), g.card ≤ f.card → g ∈ gammaC Q.chi →
        ∀ r ∈ g, (Rphi Q.chi)^[n] r = -simpleRoot i → CAgreement Q g by
      exact aux m f le_rfl hf a ha hit
    intro n
    induction n with
    | zero =>
      intro g hg hgf r hr hri
      change r = -simpleRoot i at hri
      subst r
      apply extend_negative Q g i hgf hr
      exact small _ ((Finset.card_erase_lt_of_mem hr).trans_le hg)
        ((F16.gammaC_isComplex Q.cs Q.chi).2 _ hgf _ (Finset.erase_subset _ _))
    | succ n ih' =>
      intro g hg hgf r hr hn
      by_cases hneg : ∃ j, -simpleRoot j ∈ g
      · obtain ⟨j, hj⟩ := hneg
        apply extend_negative Q g j hgf hj
        exact small _ ((Finset.card_erase_lt_of_mem hj).trans_le hg)
          ((F16.gammaC_isComplex Q.cs Q.chi).2 _ hgf _ (Finset.erase_subset _ _))
      by_cases hpos : ∃ j, Q.chi.colour j = false ∧ simpleRoot j ∈ g
      · obtain ⟨j, hc, hj⟩ := hpos
        apply extend_white_pos Q g j hc hgf hj (fun j hj => hneg ⟨j,hj⟩)
        exact small _ ((Finset.card_erase_lt_of_mem hj).trans_le hg)
          ((F16.gammaC_isComplex Q.cs Q.chi).2 _ hgf _ (Finset.erase_subset _ _))
      apply rotate_back_agreement Q g
      · intro a ha
        exact F49.C1Api.rphi_eq_c Q.chi a
          (by rintro ⟨j,h,rfl⟩; exact hpos ⟨j,h,ha⟩) (by rintro ⟨j,_,rfl⟩; exact hneg ⟨j,ha⟩)
      · apply ih' _ (Finset.card_image_le.trans hg) (rotated_face Q g hgf) _ (Finset.mem_image_of_mem _ hr)
        simpa only [Function.iterate_succ_apply] using hn

theorem annihilates_fixed {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    (y p : Q.B →₀ ℝ)
    (hy : ∀ g : Q.G, (∀ a ∈ f, grp Q g (xv Q.chi a) = xv Q.chi a) → grp Q g y = y)
    (hp : ∀ a ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) p (xv Q.chi a) = 0) :
    (F16.CoxeterMatrix.geometricForm Q.M) p y = 0 := by
  let cox := Q.chi.prod true * Q.chi.prod false
  let P := F16.CoxeterMatrix.geometricForm Q.M
  let v := -grp Q cox (xv Q.chi p)
  have hx (a : Q.B →₀ ℝ) : xv Q.chi a - grp Q cox (xv Q.chi a) = a := F44.Bridge.xv_sub Q.cs Q.chi a
  have adj (x : Q.B →₀ ℝ) : P p x = P v x - P v (grp Q cox x) := by
    have h₁ := congrArg (fun r => P r x) (hx p)
    change P (xv Q.chi p - grp Q cox (xv Q.chi p)) x = P p x at h₁
    rw [map_sub, LinearMap.sub_apply] at h₁
    dsimp only [v]
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, pairing_mul]
    linarith
  obtain ⟨w, hw, horth⟩ := agreement_on_face Q f hf
  have hv : grp Q w v = v := by
    apply horth
    intro a ha
    have h₁ := adj (xv Q.chi a)
    rw [hp _ ha] at h₁
    rw [F16.Glue.geometricForm_comm, ← hx a, map_sub]
    exact h₁.symm
  have hag (a : Q.B →₀ ℝ) (ha : a ∈ f) : grp Q (cox⁻¹*w) (xv Q.chi a) = xv Q.chi a := by
    rw [grp_mul, hw _ ha, ← grp_mul, show cox⁻¹ * (Q.chi.prod true * Q.chi.prod false) = 1 from inv_mul_cancel _, grp_one]
  have he := congrArg (grp Q cox) (hy _ hag)
  rw [← grp_mul, mul_inv_cancel_left] at he
  have he' := pairing_mul Q w v y
  rw [hv, he] at he'
  rw [adj]
  exact sub_eq_zero.mpr he'.symm

theorem annihilates_frame {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (y p : Q.B →₀ ℝ)
    (hy : ∀ g : Q.G, (∀ a ∈ f, grp Q g (lam Q a) = lam Q a) → grp Q g y = y)
    (hp : ∀ a ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) p (lam Q a) = 0) :
    (F16.CoxeterMatrix.geometricForm Q.M) p y = 0 := by
  let d := cw Q
  have self : d*d=1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hd (x : Q.B →₀ ℝ) : grp Q d (grp Q d x) = x := by rw [← grp_mul, self, grp_one]
  rw [← pairing_mul Q d p y]
  apply annihilates_fixed Q hf _ _
  · intro w hw
    have H := hy (d*w*d) (by
      intro a ha
      change grp Q (d*w*d) (grp Q d (xv Q.chi a)) = grp Q d (xv Q.chi a)
      rw [grp_mul, hd, grp_mul, hw _ ha])
    have hh := congrArg (grp Q d) H
    rw [grp_mul, grp_mul] at hh
    change grp Q d (grp Q d (grp Q w (grp Q d y))) = _ at hh
    simpa only [hd] using hh
  · intro a ha
    exact (F44.Orth.form_selfAdj Q.cs self p (xv Q.chi a)).trans (hp a ha)

end Flats

section CosetSteps

variable (Q : CoxFactor)

theorem image_simple_root (w : Q.G) (i : Q.B) : grp Q w (simpleRoot i) ∈ roots Q.cs :=
  ⟨w, i, rfl⟩

theorem parabolic_preserves_coord {L : Finset Q.B} {j : Q.B} (hj : j ∉ L)
    (p : Q.G) (hp : p ∈ parabolic Q.cs ↑L) (v : Q.B →₀ ℝ) : (grp Q p v) j = v j := by
  change p ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hp
  induction hp using Subgroup.closure_induction generalizing v with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact F8.Inv.simple_apply_apply_of_ne Q.cs i v (fun he => hj (he ▸ hi))
  | one => rw [grp_one]
  | mul p q _ _ hp hq => rw [grp_mul, hp, hq]
  | inv p _ h =>
    have he := h (grp Q p⁻¹ v)
    rw [← grp_mul, mul_inv_cancel, grp_one] at he
    exact he.symm

theorem short_reflection (r : Q.G) (j : Q.B) (hpos : IsNonneg (grp Q r (simpleRoot j)))
    (y : Q.G) (hneg : ¬ IsNonneg (grp Q (y*r) (simpleRoot j))) :
    Q.cs.length (y*(r*Q.cs.simple j*r⁻¹)) < Q.cs.length y := by
  classical
  let t := r*Q.cs.simple j*r⁻¹
  have cut (l : List Q.B) (hn : ¬IsNonneg (grp Q (Q.cs.wordProd l*r) (simpleRoot j))) :
      Q.cs.length (Q.cs.wordProd l*t) < l.length := by
    induction l with
    | nil => simp [Q.cs.wordProd_nil, hpos] at hn
    | cons i l ih =>
      by_cases htail : IsNonneg (grp Q (Q.cs.wordProd l*r) (simpleRoot j))
      · let q := Q.cs.wordProd l * r
        have he : grp Q q (simpleRoot j) = simpleRoot i := by
          by_contra hn'
          have hT : F8.TitsFacts Q.cs :=
            ⟨F8.nonneg_of_length_lt Q.cs, F8.nonpos_of_length_gt Q.cs, F8.root_nonneg_or_nonpos Q.cs⟩
          have hroot := (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i
            ⟨image_simple_root Q q j, htail⟩ hn').1.2
          apply hn
          rw [Q.cs.wordProd_cons, mul_assoc, grp_mul]
          exact hroot
        have hq : q * Q.cs.simple j * q⁻¹ = Q.cs.simple i := by
          have he' : grp Q q (simpleRoot j) = grp Q 1 (simpleRoot i) := by simpa using he
          simpa using (F16.Glue.conj_eq_of_root_eq Q.cs he')
        have h : Q.cs.wordProd (i::l)*t = Q.cs.wordProd l := by
          rw [Q.cs.wordProd_cons]
          calc
            _ = Q.cs.simple i * (q * Q.cs.simple j * q⁻¹) * Q.cs.wordProd l := by dsimp [q,t]; group
            _ = _ := by rw [hq, Q.cs.simple_mul_simple_self, one_mul]
        rw [h, List.length_cons]
        exact Nat.lt_succ_of_le (Q.cs.length_wordProd_le l)
      · have hcut := ih htail
        rw [Q.cs.wordProd_cons, mul_assoc, List.length_cons]
        have hle := Q.cs.length_mul_le (Q.cs.simple i) (Q.cs.wordProd l*t)
        rw [Q.cs.length_simple] at hle
        omega
  obtain ⟨l, hl, rfl⟩ := Q.cs.exists_isReduced y
  rw [hl.eq]
  exact cut l hneg

theorem monotone_reflection {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (y r : Q.G) (j : Q.B) (hr : IsNonneg (grp Q r (simpleRoot j)))
    (hm : IsNonneg (grp Q (y*r) (simpleRoot j))) :
    tb (y*(cw Q)⁻¹) ≤ tb (y*(r*Q.cs.simple j*r⁻¹)*(cw Q)⁻¹) := by
  classical
  let t := r*Q.cs.simple j*r⁻¹
  let b := y*(cw Q)⁻¹
  let b' := y*t*(cw Q)⁻¹
  change tb b ≤ tb b'
  by_cases hs : ∃ k ∉ L, (grp Q (y*r) (simpleRoot j)) k ≠ 0
  · obtain ⟨k, hk, hnz⟩ := hs
    have hp : 0 < (grp Q (y*r) (simpleRoot j)) k := lt_of_le_of_ne (hm k) hnz.symm
    obtain ⟨z', ⟨a, ha, hzz⟩, hh⟩ := blockMin_exists Q L b'
    have hy' : z' = a*y*t := by rw [hzz]; dsimp [b']; group
    have hr' : grp Q (z'*r) (simpleRoot j) = -grp Q a (grp Q (y*r) (simpleRoot j)) := by
      have he : z'*r = a*(y*r)*Q.cs.simple j := by rw [hy']; dsimp [t]; group
      rw [he, grp_mul, show grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j from
        F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs j, map_neg, grp_mul]
    have hn : ¬IsNonneg (grp Q (z'*r) (simpleRoot j)) := by
      intro h
      have hc := h k
      rw [hr', Finsupp.neg_apply, parabolic_preserves_coord Q hk a ha] at hc
      linarith
    have hlt := short_reflection Q r j hr z' hn
    have hold : kap Q L b ≤ Q.cs.length (z'*t) := by
      apply Nat.sInf_le
      refine ⟨a, ha, ?_⟩
      congr 1
      rw [hy']
      have h2 : t*t = 1 := by
        calc
          _ = r*(Q.cs.simple j*Q.cs.simple j)*r⁻¹ := by dsimp [t]; group
          _ = _ := by rw [Q.cs.simple_mul_simple_self]; group
      dsimp only [b]
      rw [mul_assoc (a*y) t t, h2, mul_one]
      group
    exact (htb.2 _ _ (hold.trans_lt (hlt.trans_eq hh))).le
  · push Not at hs
    obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights Q.cs
    have hcon : (y*r)*Q.cs.simple j*(y*r)⁻¹ ∈ parabolic Q.cs ↑L := by
      have hfin := F20.Glue.fixer_fundamentalWeights Q.cs hω (↑L : Set Q.B)ᶜ ((y*r)*Q.cs.simple j*(y*r)⁻¹)
      rw [compl_compl] at hfin
      apply hfin.mp
      intro k hk
      change F16.CoxeterSystem.geometricRepresentation Q.cs ((y*r)*Q.cs.simple j*(y*r)⁻¹) (ω k) = ω k
      rw [F16.Glue.geometricRepresentation_conj_apply, F44.Orth.form_weight hω]
      change ω k - (2 * (grp Q (y*r) (simpleRoot j)) k) • _ = _
      rw [hs k hk]
      simp
    have he : b'*b⁻¹ = (y*r)*Q.cs.simple j*(y*r)⁻¹ := by dsimp [b,b',t]; group
    exact ((htb.1 _ _).mpr (he ▸ hcon)).le

theorem monotone_parabolic {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (z r : Q.G) (J : Set Q.B) (hr : ∀ j ∈ J, IsNonneg (grp Q r (simpleRoot j)))
    (hz : F7.IsMinRep Q.cs J (z*r)) (w : Q.G) (hw : w ∈ parabolic Q.cs J) :
    tb (z*(cw Q)⁻¹) ≤ tb (z*(r*w*r⁻¹)*(cw Q)⁻¹) := by
  classical
  let Bx := fun x : Q.G => z*(r*x*r⁻¹)*(cw Q)⁻¹
  have path (l : List Q.B) (hj : ∀ i ∈ l, i ∈ J) (x : Q.G) (hx : x ∈ parabolic Q.cs J)
      (hred : Q.cs.length (x*Q.cs.wordProd l) = Q.cs.length x + l.length) :
      tb (Bx x) ≤ tb (Bx (x*Q.cs.wordProd l)) := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      have hi := hj i (by simp)
      have hx' := (parabolic Q.cs J).mul_mem hx (F9.Glue.simple_mem_parabolic Q.cs hi)
      have hjoin := Q.cs.length_mul_le (x*Q.cs.simple i) (Q.cs.wordProd l)
      have hlen := Q.cs.length_mul_le x (Q.cs.simple i)
      rw [Q.cs.length_simple] at hlen
      have hword := Q.cs.length_wordProd_le l
      rw [Q.cs.wordProd_cons, ← mul_assoc] at hred ⊢
      rw [List.length_cons] at hred
      have hab : Q.cs.length x < Q.cs.length (x*Q.cs.simple i) := by omega
      have hstep : Q.cs.length ((z*r)*x) < Q.cs.length (((z*r)*x)*Q.cs.simple i) := by
        rw [mul_assoc (z*r) x (Q.cs.simple i), F2.CoxParabolic.length_mul_of_isMinimalCosetRep Q.cs hz hx,
          F2.CoxParabolic.length_mul_of_isMinimalCosetRep Q.cs hz hx']
        omega
      have hpos := F16.Glue.nonneg_of_length_lt Q.cs _ i hstep
      let y := z*(r*x*r⁻¹)
      have hy : y*r = z*r*x := by dsimp [y]; group
      have h1 := monotone_reflection Q htb y r i (hr i hi) (hy ▸ hpos)
      have hId : y*(r*Q.cs.simple i*r⁻¹) = z*(r*(x*Q.cs.simple i)*r⁻¹) := by dsimp [y]; group
      rw [hId] at h1
      exact h1.trans (ih (fun j hj' => hj j (List.mem_cons_of_mem i hj')) _ hx' (by omega))
  obtain ⟨l, hl, hJ, he⟩ := F8.Bridge.exists_isReduced_wordProd_eq_of_mem_parabolic Q.cs hw
  have h := path l hJ 1 (parabolic Q.cs J).one_mem (by simp [hl.eq])
  simpa [Bx, he] using h

end CosetSteps

section Chamber

variable (Q : CoxFactor)

theorem canonical_fixers (f : Finset (Q.B →₀ ℝ)) :
    ∃ r : Q.G, ∃ J : Set Q.B, F7.IsMinRep Q.cs J r ∧
      ∀ w : Q.G, (∀ a ∈ f, grp Q w (lam Q a) = lam Q a) ↔ r⁻¹*w*r ∈ parabolic Q.cs J := by
  classical
  let U := Submodule.span ℝ ((lam Q) '' (f : Set (Q.B →₀ ℝ)))
  have hall (w : Q.G) :
      (∀ a ∈ f, grp Q w (lam Q a) = lam Q a) ↔ ∀ x ∈ U, grp Q w x = x := by
    constructor
    · intro h
      have hker : U ≤ LinearMap.ker (grp Q w - LinearMap.id) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a, ha, rfl⟩
        change grp Q w (lam Q a) - lam Q a = 0
        exact sub_eq_zero.mpr (h a ha)
      intro x hx
      exact sub_eq_zero.mp (show grp Q w x - x = 0 from hker hx)
    · intro h a ha
      exact h _ (Submodule.subset_span ⟨a,ha,rfl⟩)
  obtain ⟨x, hx, hgen⟩ := F49.OptStab.exists_generic Q.cs U
  have hgeneric (w : Q.G) : (∀ a ∈ f, grp Q w (lam Q a) = lam Q a) ↔ grp Q w x = x := by
    rw [hall]
    constructor
    · exact fun h => h x hx
    · intro h
      apply (F49.stab_subspace Q.cs U w).mpr
      have incl : {s : Q.G | Q.cs.IsReflection s ∧ grp Q s x = x} ⊆
          {s : Q.G | Q.cs.IsReflection s ∧ ∀ y ∈ U, grp Q s y = y} :=
        fun _ h => ⟨h.1, hgen _ h.1 h.2⟩
      exact Subgroup.closure_mono incl (F49.OptStab.fix_point Q.cs x w h)
  obtain ⟨t, ht⟩ := F9.Glue.exists_mem_closedChamber Q.cs x
  let J := F9.wallIndices Q.M (grp Q t x)
  obtain ⟨a, ha, m, he, hm, _⟩ := F7.exists_mul_minRepLeft Q.cs J t
  have hai := (F9.Glue.fix_iff_mem_parabolic Q.cs ht a⁻¹).mpr ((parabolic Q.cs J).inv_mem ha)
  have heq : grp Q m x = grp Q t x := by
    calc
      _ = grp Q a⁻¹ (grp Q t x) := by rw [he, ← grp_mul, inv_mul_cancel_left]
      _ = _ := hai
  refine ⟨m⁻¹, J, (F7.Bridge.isMinRepLeft_iff_inv ..).mp hm, ?_⟩
  intro w
  rw [hgeneric, inv_inv]
  have hfix := F9.Glue.fix_iff_mem_parabolic Q.cs ht (m*w*m⁻¹)
  change grp Q (m*w*m⁻¹) (grp Q t x) = grp Q t x ↔ m*w*m⁻¹ ∈ parabolic Q.cs J at hfix
  rw [← hfix, ← heq]
  have H := F49.OptStab.fix_conj_iff Q.cs m (m*w*m⁻¹) x
  rwa [show m⁻¹*(m*w*m⁻¹)*m=w by group] at H

theorem positive_basis {r : Q.G} {J : Set Q.B} (hmin : F7.IsMinRep Q.cs J r)
    {j : Q.B} (hj : j ∈ J) : IsNonneg (grp Q r (simpleRoot j)) := by
  have hle := hmin (Q.cs.simple j) (F9.Glue.simple_mem_parabolic Q.cs hj)
  apply F16.Glue.nonneg_of_length_lt
  rcases Q.cs.length_mul_simple r j with h | h <;> omega

theorem canonical_contains_simple {r : Q.G} {J : Set Q.B} (hmin : F7.IsMinRep Q.cs J r)
    {k : Q.B} (h : r⁻¹*Q.cs.simple k*r ∈ parabolic Q.cs J) :
    ∃ j ∈ J, grp Q r (simpleRoot j) = simpleRoot k := by
  classical
  obtain h' | ⟨j, hj, he⟩ := F7.DC.deodhar Q.cs J r hmin k
  · exfalso
    have h1 := hmin _ h
    have h2 := h' _ ((parabolic Q.cs J).inv_mem h)
    have he : r*(r⁻¹*Q.cs.simple k*r) = Q.cs.simple k*r := by group
    rw [he] at h1
    have he' : (Q.cs.simple k*r)*(r⁻¹*Q.cs.simple k*r)⁻¹ = r := by group
    rw [he'] at h2
    rcases Q.cs.length_simple_mul r k with h3 | h3 <;> omega
  · refine ⟨j,hj,?_⟩
    have he' : Q.cs.simple k = r*Q.cs.simple j*r⁻¹ :=
      calc
        _ = (Q.cs.simple k*r)*r⁻¹ := by group
        _ = _ := by rw [he]
    have hT : F8.TitsFacts Q.cs :=
      ⟨F8.nonneg_of_length_lt Q.cs,F8.nonpos_of_length_gt Q.cs,F8.root_nonneg_or_nonpos Q.cs⟩
    apply F8.Roots.eq_of_isRootReflection Q.cs hT (t := Q.cs.simple k)
      (F8.Inv.simpleRoot_mem_positiveRoots Q.cs k)
      (show grp Q r (simpleRoot j) ∈ F8.positiveRoots Q.cs from ⟨image_simple_root Q r j, positive_basis Q hmin hj⟩)
    · exact ⟨1,k,by simp,by simp⟩
    · exact ⟨r,j,rfl,he'⟩

theorem conjugate_fixes_iff (r : Q.G) (j : Q.B) (v : Q.B →₀ ℝ) :
    grp Q (r*Q.cs.simple j*r⁻¹) v = v ↔ F16.CoxeterMatrix.geometricForm Q.M (grp Q r (simpleRoot j)) v = 0 := by
  rw [grp,F16.Glue.geometricRepresentation_conj_apply]
  change v - (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q r (simpleRoot j)) v) •
    grp Q r (simpleRoot j) = v ↔ _
  have hne := F9.Glue.root_ne_zero Q.cs (image_simple_root Q r j)
  simp [sub_eq_self, smul_eq_zero, hne]

theorem weight_fixed_on_positive_wall {J : Set Q.B} {g : Q.G} (hg : g ∈ parabolic Q.cs J)
    {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (v : Q.B →₀ ℝ) (hfix : grp Q g v = v)
    (hv : ∀ i ∈ J, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v)
    (j : Q.B) (hj : j ∈ J) (hpos : 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) v) :
    grp Q g (ω j) = ω j := by
  classical
  let P := F16.CoxeterMatrix.geometricForm Q.M
  let d (i : Q.B) := if i ∈ J then (0 : ℝ) else |P (simpleRoot i) v| + 1
  let x := v + ∑ i, d i • ω i
  have gall : ∀ i ∈ Jᶜ, grp Q g (ω i) = ω i := by
    apply (F20.Glue.fixer_fundamentalWeights Q.cs hω Jᶜ g).mpr
    rw [compl_compl]
    exact hg
  have hfx : grp Q g x = x := by
    dsimp only [x]
    rw [map_add, hfix, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · simp [d, hi]
    · rw [map_smul, gall i hi]
  have coord (i : Q.B) : P (simpleRoot i) x = P (simpleRoot i) v + d i := by
    simp [x, map_sum, map_smul, P, hω, smul_eq_mul]
  have hclosed : x ∈ F9.closedChamber Q.M := by
    intro i
    change 0 ≤ P (simpleRoot i) x
    rw [coord]
    by_cases hi : i ∈ J
    · simpa [d, hi] using hv i hi
    · simp only [d, if_neg hi]
      linarith [neg_abs_le (P (simpleRoot i) v)]
  let T := F9.wallIndices Q.M x
  have hmem : g ∈ parabolic Q.cs T := (F9.Glue.fix_iff_mem_parabolic Q.cs hclosed _).mp hfx
  have hall := (F20.Glue.fixer_fundamentalWeights Q.cs hω Tᶜ g).mpr (by rw [compl_compl]; exact hmem)
  apply hall j
  change P (simpleRoot j) x ≠ 0
  rw [coord, show d j = 0 from if_pos hj, add_zero]
  exact ne_of_gt hpos

end Chamber

section Ascent

variable (Q : CoxFactor)

theorem ascent_reflection {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (z : Q.G) (f : Finset (Q.B →₀ ℝ)) (k : Q.B)
    (hf : insert (-simpleRoot k) f ∈ gammaC Q.chi) (hnd : ¬DR Q z k)
    (hfix : ∀ a ∈ f, grp Q (Q.cs.simple k) (lam Q a) = lam Q a)
    (ω : Q.B → Q.B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (t : ℝ) (ht : t ≠ 0) (hweight : lam Q (-simpleRoot k) = t • ω k)
    (hmove : ∃ w : Q.G, tb (z*w*(cw Q)⁻¹) < tb (z*(cw Q)⁻¹) ∧
      ∀ a ∈ f, grp Q w (lam Q a) = lam Q a) :
    ∃ s : Q.G, Q.cs.length (z*s) < Q.cs.length z ∧
      ∀ a ∈ insert (-simpleRoot k) f, grp Q s (lam Q a) = lam Q a := by
  classical
  let P := F16.CoxeterMatrix.geometricForm Q.M
  obtain ⟨r, J, hmin, hH⟩ := canonical_fixers Q f
  let β (j : Q.B) := grp Q r (simpleRoot j)
  let ω' (j : Q.B) := grp Q r (ω j)
  have hβ (i j : Q.B) : P (β i) (ω' j) = if i=j then 1 else 0 :=
    (pairing_mul Q r _ _).trans (hω j i)
  have hperp {i : Q.B} (hi : i ∈ J) {a : Q.B →₀ ℝ} (ha : a ∈ f) : P (β i) (lam Q a) = 0 := by
    have hsi := (hH (r*Q.cs.simple i*r⁻¹)).mpr (by
      rw [show r⁻¹*(r*Q.cs.simple i*r⁻¹)*r = Q.cs.simple i by group]
      exact F9.Glue.simple_mem_parabolic Q.cs hi)
    exact (conjugate_fixes_iff Q r i _).mp (hsi a ha)
  obtain ⟨i, hi, his⟩ := canonical_contains_simple Q hmin ((hH _).mp hfix)
  change β i = simpleRoot k at his
  have hwall (j : Q.B) (hj : j ∈ J) (hji : j ≠ i) : β j k = 0 := by
    by_contra hne
    have hpos : 0 < β j k := lt_of_le_of_ne (positive_basis Q hmin hj k) (Ne.symm (show β j k ≠ 0 from hne))
    let v := grp Q r⁻¹ (ω k)
    have hval (l : Q.B) : P (simpleRoot l) v = β l k := by
      rw [← pairing_mul Q r]
      change P (β l) (grp Q r (grp Q r⁻¹ (ω k))) = _
      rw [← grp_mul, mul_inv_cancel, grp_one, F44.Orth.form_weight hω]
    have hy (g : Q.G) (hg : ∀ a ∈ insert (-simpleRoot k) f, grp Q g (lam Q a) = lam Q a) :
        grp Q g (ω' j) = ω' j := by
      have hgJ := (hH g).mp (fun a ha => hg a (Finset.mem_insert_of_mem ha))
      have hωk := hg _ (Finset.mem_insert_self ..)
      rw [hweight] at hωk
      have hgw : grp Q g (ω k) = ω k := (F49.OptStab.fix_smul_iff Q.cs g t ht _).mp hωk
      have hv : grp Q (r⁻¹*g*r) v = v := by
        dsimp [v]; rw [grp_mul, ← grp_mul Q r r⁻¹, mul_inv_cancel, grp_one, grp_mul, hgw]
      have h := weight_fixed_on_positive_wall Q hgJ hω v hv
        (fun l hl => (hval l).symm ▸ positive_basis Q hmin hl k) j hj ((hval j).symm ▸ hpos)
      exact (F49.OptStab.fix_conj_iff Q.cs r g (ω j)).mp h
    let p := β j - (β j k) • β i
    have hp (a : Q.B →₀ ℝ) (ha : a ∈ insert (-simpleRoot k) f) : P p (lam Q a) = 0 := by
      dsimp only [p]
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [hweight, map_smul, map_smul, smul_eq_mul, smul_eq_mul, F44.Orth.form_weight hω, his, hω, if_pos rfl]
        ring
      · rw [hperp hj ha, hperp hi ha]
        ring
    have H := annihilates_frame Q hf (ω' j) p hy hp
    change P (β j - (β j k) • β i) (ω' j) = 0 at H
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hβ j j, hβ i j, if_pos rfl, if_neg hji.symm] at H
    norm_num at H
  have hnm : ¬ F7.IsMinRep Q.cs J (z*r) := by
    intro h
    obtain ⟨w, hlt, hw⟩ := hmove
    have ht' := monotone_parabolic Q htb z r J (fun j hj => positive_basis Q hmin hj) h
      (r⁻¹*w*r) ((hH w).mp hw)
    have he : r*(r⁻¹*w*r)*r⁻¹=w := by group
    rw [he] at ht'
    exact (not_lt_of_ge ht') hlt
  rw [F7.DC.isMinRep_iff] at hnm
  push Not at hnm
  obtain ⟨j, hj, hd⟩ := hnm
  have hroot := image_simple_root Q (z*r) j
  have hn : ¬ IsNonneg (grp Q (z*r) (simpleRoot j)) := fun h =>
    (F9.Glue.root_nonneg_or_nonpos Q.cs _ hroot).2 ⟨h,F9.Glue.nonpos_of_length_gt Q.cs _ j hd⟩
  have hji : j ≠ i := by
    rintro rfl
    apply hn
    rw [grp_mul, show grp Q r (simpleRoot j) = _ from his]
    apply F16.Glue.nonneg_of_length_lt
    change ¬Q.cs.length (z*Q.cs.simple k) < Q.cs.length z at hnd
    rcases Q.cs.length_mul_simple z k with H | H <;> omega
  let s := r*Q.cs.simple j*r⁻¹
  refine ⟨s, short_reflection Q r j (positive_basis Q hmin hj) z hn, ?_⟩
  intro a ha
  apply (conjugate_fixes_iff Q r j _).mpr
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rw [hweight,map_smul,smul_eq_mul,F44.Orth.form_weight hω,hwall j hj hji,mul_zero]
  · exact hperp hj ha

end Ascent

theorem frame_fix_iff (Q : CoxFactor) (s : Q.G) (r : Q.B →₀ ℝ) :
    grp Q s (lam Q r) = lam Q r ↔
      grp Q (cw Q*s*(cw Q)⁻¹) (xv Q.chi r) = xv Q.chi r := by
  have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  simpa only [lam, grp, hc] using (F49.OptStab.fix_conj_iff Q.cs (cw Q) s (xv Q.chi r)).symm

theorem order_coset {Q : CoxFactor} {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (a b : Q.G) (ha : a ∈ parabolic Q.cs ↑L) : tb (a*b) = tb b := by
  apply Eq.symm
  apply (htb.1 _ _).mpr
  simpa [mul_assoc] using ha

theorem ascent_step {Q : CoxFactor} {F : F16.Refl} {u b z : Q.G} {L : Finset Q.B}
    {tb : Q.G → ℕ} (hn : IsNF Q L u 1) (htb : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {a t : Finset (AtomOf (CPFVtx Q.B))} (ha : a ⊆ Ablk Q F u 1 L b) (ht : t ∈ Mblk Q F u 1 L b)
    {v : AtomOf (CPFVtx Q.B)} (hv : v ∈ Ablk Q F u 1 L b) (hnv : v ∉ Rblk Q F u 1 L b z)
    (hold : a ∪ t ∈ Oblk Q F u 1 L tb b) : insert v a ∪ t ∈ Oblk Q F u 1 L tb b := by
  classical
  by_cases hva : v ∈ a
  · simpa only [Finset.insert_eq_of_mem hva] using hold
  let A := Ablk Q F u 1 L b
  let f := labels Q (a ∪ t)
  obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hv).2.1
  obtain ⟨k, hk, hvk⟩ := (Finset.mem_filter.mp hv).2.2 v₀ hv₀
  have hnd : ¬DR Q z k := fun h => hnv (Finset.mem_filter.mpr ⟨hv,k,⟨v₀,hv₀,hvk⟩,h⟩)
  have hfull := full_faces Q hn t ht
  obtain ⟨hK,g,_,hsh⟩ := Finset.mem_filter.mp hfull
  have hsv := singleton_of_N_label hK hsh (Finset.mem_union_left t hv) hv₀ hk hvk
  have hsub : a ∪ t ⊆ A ∪ t := Finset.union_subset_union ha Finset.Subset.rfl
  have hu := block_down hfull (Finset.union_subset_union (Finset.insert_subset hv ha) (show t ⊆ t from Finset.Subset.rfl))
  have hΓ : insert (-simpleRoot k) f ∈ gammaC Q.chi := by
    apply (F16.gammaC_isComplex Q.cs Q.chi).2 _ (labels_piece Q hK) _
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (mem_labels Q).mpr ⟨v, Finset.mem_union_left _ hv, v₀, hv₀, hvk⟩
    · obtain ⟨D,hD,x,hx,rfl⟩ := (mem_labels Q).mp hr
      exact (mem_labels Q).mpr ⟨D,hsub hD,x,hx,rfl⟩
  have hsk : ∀ r ∈ f, grp Q (Q.cs.simple k) (lam Q r) = lam Q r := by
    intro r hr
    obtain ⟨D,hD,x,hx,rfl⟩ := (mem_labels Q).mp hr
    apply (frame_fix_iff Q _ _).mpr
    apply frame_simple_fixes
    rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨j,hj,hrj⟩ := (Finset.mem_filter.mp (ha hD)).2.2 x hx
      have hkj : k ≠ j := by
        rintro rfl
        have hD' := Finset.mem_union_left t (ha hD)
        have hsD := singleton_of_N_label hK hsh hD' hx hj hrj
        have he := F16.cpf_root_injOn Q.cs Q.chi _ (Finset.mem_filter.mp hK).2 _
          (Finset.mem_biUnion.mpr ⟨D,hD',hx⟩) _
          (Finset.mem_biUnion.mpr ⟨v,Finset.mem_union_left _ hv,hv₀⟩) (hrj.trans hvk.symm)
        have hval : D.val = v.val := hsD.symm.trans ((congrArg (fun y : CPFVtx Q.B => ({y} : Finset _)) he).trans hsv)
        have heq : D = v := by cases D; cases v; exact congrArg AtomOf.mk hval
        exact hva (heq ▸ hD)
      rw [hrj]
      exact F44.JvS.neg_simpleRoot_apply_ne hkj
    · exact cross_zero Q hn hv hv₀ hk hvk ht hD hx
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  obtain ⟨c,hc,hxv⟩ := frame_weight F hω hk
  have hweight : lam Q (-simpleRoot k) = c • ω k := by
    rw [lam,hxv,map_smul,← grp_mul, show cw Q*cw Q=1 from F44.Bridge.prod_mul_self Q.cs Q.chi false,grp_one]
  have hmove : ∃ w : Q.G, tb (z*w*(cw Q)⁻¹) < tb (z*(cw Q)⁻¹) ∧
      ∀ r ∈ f, grp Q w (lam Q r) = lam Q r := by
    obtain ⟨p,hp,he⟩ := hz.1
    obtain ⟨w,hw,hfix⟩ := (old_iff_stabilizing_sheet htb (Finset.mem_filter.mp hold).1).mp hold
    let w' := (cw Q)⁻¹*w*cw Q
    refine ⟨w', ?_, ?_⟩
    · have ht' : z*w'*(cw Q)⁻¹ = p*(b*w) := by rw [he]; dsimp [w']; group
      have h0 : z*(cw Q)⁻¹ = p*b := by rw [he]; group
      rwa [ht',h0,order_coset htb p _ hp,order_coset htb p _ hp]
    · intro r hr
      obtain ⟨D,hD,x,hx,rfl⟩ := (mem_labels Q).mp hr
      apply (frame_fix_iff Q w' _).mpr
      rw [show cw Q*w'*(cw Q)⁻¹=w by dsimp [w']; group]
      exact hfix D hD x hx
  obtain ⟨s,hlen,hfix⟩ := ascent_reflection Q htb z f k hΓ hnd hsk ω hω c hc hweight hmove
  apply old_of_shorter_sheet htb hz hu s hlen
  intro D hD x hx
  apply (frame_fix_iff Q s _).mp
  apply hfix
  rcases Finset.mem_union.mp hD with hd | hd
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [← hsv, Finset.mem_singleton] at hx
      rw [hx,hvk]
      exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem ((mem_labels Q).mpr ⟨D,Finset.mem_union_left _ hd,x,hx,rfl⟩)
  · exact Finset.mem_insert_of_mem ((mem_labels Q).mpr ⟨D,Finset.mem_union_right _ hd,x,hx,rfl⟩)

end U03Aux

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

theorem piece_complex (δ : Equiv.Perm Q.B) : IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem disjoint_A_of_M {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u 1 L b) :
    Disjoint τ (Ablk Q F u 1 L b) := by
  classical
  exact Finset.disjoint_left.mpr fun a ha hA =>
    (Finset.mem_filter.mp hτ).2 a ha (Finset.mem_filter.mp hA).2

theorem link_in_M : link (Ublk Q F u 1 L b) (Ablk Q F u 1 L b) ⊆ Mblk Q F u 1 L b := by
  classical
  intro τ hτ
  obtain ⟨hU,hdisj,_⟩ := Finset.mem_filter.mp hτ
  apply Finset.mem_filter.mpr
  refine ⟨hU,fun a ha hn => ?_⟩
  apply Finset.disjoint_left.mp hdisj ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ,hU,ha⟩,hn⟩

theorem nfree_pairs (ha : Ablk Q F u 1 L b = ∅) :
    Mblk Q F u 1 L b = Ublk Q F u 1 L b ∧
    Mpblk Q F u 1 L tb b = Oblk Q F u 1 L tb b := by
  classical
  have hfree : ∀ σ ∈ Ublk Q F u 1 L b, ∀ A ∈ σ, ¬ IsNAtom Q F A := by
    intro σ hσ A hA hN
    have : A ∈ Ablk Q F u 1 L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ, hσ, hA⟩, hN⟩
    simp [ha] at this
  have hM : Mblk Q F u 1 L b = Ublk Q F u 1 L b := by
    ext σ
    exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hfree σ h⟩⟩
  exact ⟨hM, by simp [Mpblk, Oblk, hM, ha]⟩

/-- A common label stabilizer producing a shorter frame places the whole face in an earlier block. -/
theorem old_of_shorter_frame {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (v : Q.G) (hlen : Q.cs.length (z * v) < Q.cs.length z)
    (hfix : ∀ A ∈ σ, ∀ x ∈ A.val,
      grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root) = xv Q.chi x.root) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  classical
  let b' := z * v * (cw Q)⁻¹
  have hle : kap Q L b' ≤ Q.cs.length (z * v) := by
    apply Nat.sInf_le
    exact ⟨1, (F16.parabolic Q.cs ↑L).one_mem, by simp [b', mul_assoc]⟩
  have ht : tb b' < tb b := ho.2 _ _ (hle.trans_lt (hlen.trans_eq hz.2))
  obtain ⟨hpiece, g, hg, hsheet⟩ := Finset.mem_filter.mp hs
  obtain ⟨g₀, hg₀, hz₀⟩ := hz.1
  refine Finset.mem_filter.mpr ⟨hpiece, b', ht, g * g₀⁻¹,
    (F16.parabolic Q.cs ↑L).mul_mem hg ((F16.parabolic Q.cs ↑L).inv_mem hg₀), ?_⟩
  have hword : g * g₀⁻¹ * b' = (g * b) * (cw Q * v * (cw Q)⁻¹) := by
    simp [b', hz₀, mul_assoc]
  intro A hA x hx
  rw [hword]
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs _ _
  rw [map_mul]
  change x.pt = grp Q (g * b) (grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root))
  rw [hfix A hA x hx]
  exact hsheet A hA x hx

theorem parabolic_fixes {y : Q.B →₀ ℝ} (hy : ∀ i ∈ L, grp Q (Q.cs.simple i) y = y)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g y = y := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact hy i hi
  | one => simp [grp]
  | mul a b _ _ ia ib =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs (a * b) y = y
    rw [map_mul]
    change grp Q a (grp Q b y) = y
    rw [ib, ia]
  | inv a _ ia =>
    calc
      grp Q a⁻¹ y = grp Q a⁻¹ (grp Q a y) := congrArg (grp Q a⁻¹) ia.symm
      _ = grp Q (a⁻¹ * a) y := by simp only [grp, map_mul] <;> rfl
      _ = y := by simp [grp]

theorem neg_simple_ne_simple (i j : Q.B) : -simpleRoot i ≠ simpleRoot j := by
  intro h
  have hi := congrArg (fun a : Q.B →₀ ℝ => a i) h
  by_cases hij : i = j
  · subst j
    norm_num [simpleRoot] at hi
  · simp [simpleRoot, hij, Ne.symm hij] at hi

theorem fixed_N_label (k : Q.B) (hk : InJ Q F k) (x : CPFVtx Q.B) (hx : x.root = -simpleRoot k) :
    (pieceT Q (some F) u 1 x).root = x.root := by
  have hd : (dact (1 : Equiv.Perm Q.B) x).root = x.root := by
    change Finsupp.mapDomain id x.root = x.root
    simp
  cases F with
  | S =>
    change Sphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root = x.root
    rw [hd, hx, Sphi, if_pos ⟨k, hk, rfl⟩]
  | SR =>
    change Sphi Q.chi (Rphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root) = x.root
    have h₁ : ¬ ∃ i, Q.chi.colour i = false ∧ -simpleRoot k = simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q k i hi
    have h₂ : ¬ ∃ i, Q.chi.colour i = false ∧ simpleRoot k = -simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q i k hi.symm
    rw [hd, hx, Rphi, if_neg h₁, if_pos ⟨k, hk, rfl⟩, neg_neg, Sphi, if_neg h₂,
      if_pos ⟨k, hk, Or.inl rfl⟩]

theorem N_point (A : AtomOf (CPFVtx Q.B)) (ha : A ∈ Ablk Q F u 1 L b) (x : CPFVtx Q.B) (hx : x ∈ A.val) :
    (pieceT Q (some F) u 1 x).pt = pLin Q u 1 x.pt := by
  classical
  obtain ⟨σ,hσ,hA⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  have hm := (Finset.mem_filter.mp hσ).1
  have hc : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hm).2
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hc (Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  obtain ⟨k,hk,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F A).2 x hx
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt =
    grp Q u (Finsupp.mapDomain id x.pt)
  rw [hid, Finsupp.mapDomain_id]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _
    rw [F44.sx_eq Q.cs Q.chi _ hy, if_pos ⟨k,hk,hr⟩] <;> rfl
  | SR =>
    change (SRx Q.chi _).pt = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_pos ⟨k,hk,hr⟩] <;> rfl

noncomputable def complementWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

theorem complementWord_sq : complementWord Q F * complementWord Q F = 1 := by
  have hw := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hb := F44.Bridge.prod_mul_self Q.cs Q.chi true
  cases F with
  | S => exact hw
  | SR =>
    let w := Q.chi.prod false
    let g := Q.chi.prod true
    change w*g*w*(w*g*w) = 1
    calc
      _ = w*(g*(w*w)*g)*w := by group
      _ = 1 := by change w*(g*(w*w)*g)*w = 1; rw [show w*w=1 from hw,mul_one,show g*g=1 from hb,mul_one,hw]

theorem complement_pairing (k : Q.B) (hk : InJ Q F k) (a : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q (complementWord Q F) (xv Q.chi (-simpleRoot k))) (xv Q.chi a) =
    F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi (-simpleRoot k)) (xv Q.chi a) + a k / 2 := by
  cases F with
  | S =>
    change F16.CoxeterMatrix.geometricForm Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs
      (Q.chi.prod false) (xv Q.chi (-simpleRoot k))) _ = _
    rw [F44.Orth.cw_xv_neg_white Q.cs Q.chi hk, map_add, LinearMap.add_apply, (F44.form_xv Q.cs Q.chi a).1 k hk]
  | SR =>
    change F16.CoxeterMatrix.geometricForm Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs
      (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi (-simpleRoot k))) _ = _
    rw [F44.Orth.cwcbcw_xv_neg_black Q.cs Q.chi hk, map_add, LinearMap.add_apply, (F44.form_xv Q.cs Q.chi a).2 k hk]

theorem B_partner (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (hB : ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k) :
    let t := pieceT Q (some F) u 1 x
    t.pt = -grp Q u x.pt ∧ xv Q.chi t.root = -grp Q (complementWord Q F) (xv Q.chi x.root) := by
  classical
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt = _ ∧
    xv Q.chi (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).root = _
  rw [hid]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi x.root) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = false ∧ (act Q.cs u x).root = -simpleRoot i := hB
    have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
      rintro ⟨i,hi,he⟩
      exact hB ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi, he⟩
    constructor
    · rw [F44.sx_eq Q.cs Q.chi _ hy, if_neg h₀] <;> rfl
    · rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi, F32.tauC, if_neg hτ]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).1
  | SR =>
    change (SRx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi (Rphi Q.chi x.root)) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = true ∧ (act Q.cs u x).root = -simpleRoot i := hB
    constructor
    · rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_neg h₀] <;> rfl
    · rw [F44.Vert.srphi_other Q.cs Q.chi ha hB]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).2

theorem coefficient_zero (k : Q.B) (hk : InJ Q F k) (s : Q.G) (a : Q.B →₀ ℝ)
    (hN : grp Q u (grp Q s (xv Q.chi (-simpleRoot k))) = grp Q s (xv Q.chi (-simpleRoot k)))
    (hB : grp Q u (grp Q s (xv Q.chi a)) = grp Q s (grp Q (complementWord Q F) (xv Q.chi a))) :
    a k = 0 := by
  let G := F16.CoxeterMatrix.geometricForm Q.M
  let n := xv Q.chi (-simpleRoot k)
  let v := xv Q.chi a
  have hu := F16.Glue.geometricForm_geometricRepresentation Q.cs u (grp Q s n) (grp Q s v)
  change G (grp Q u (grp Q s n)) (grp Q u (grp Q s v)) = G (grp Q s n) (grp Q s v) at hu
  rw [hN,hB] at hu
  have Hs (p q) : G (grp Q s p) (grp Q s q) = G p q :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs s p q
  rw [Hs,Hs] at hu
  have hcomp := complement_pairing Q F k hk a
  have ha := F44.Orth.form_selfAdj Q.cs (complementWord_sq Q F) n v
  change G (grp Q (complementWord Q F) n) v = G n (grp Q (complementWord Q F) v) at ha
  change G (grp Q (complementWord Q F) n) v = G n v + a k / 2 at hcomp
  linarith

theorem fixed_N_of_vertex_formula
    (hN : ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val,
      (pieceT Q (some F) u 1 x).pt = pLin Q u 1 x.pt) :
    ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val, pLin Q u 1 x.pt = x.pt := by
  classical
  intro A ha x hx
  obtain ⟨σ, hσ, haσ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hK, g, hg, hsheet⟩ := Finset.mem_filter.mp hσ
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1 haσ
  obtain ⟨v, hv, hev⟩ := Finset.mem_map.mp has
  have heq : v = A.val := congrArg AtomOf.val hev
  have hinv : A.val.image (pieceT Q (some F) u 1) = A.val := by
    rw [← heq]
    exact (Finset.mem_filter.mp hv).2.2.1
  have hx' : pieceT Q (some F) u 1 x ∈ A.val := by
    rw [← hinv]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨k, hk, hroot⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F A).2 x hx
  have hr := fixed_N_label Q F u k hk x hroot
  have hy := hN A ha x hx
  rw [← hy, hsheet A haσ _ hx', hr, ← hsheet A haσ _ hx]

theorem common_sheet_of_fixed_N (hnf : IsNF Q L u 1)
    (hfix : ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val, pLin Q u 1 x.pt = x.pt) :
    InSheet Q b (Ablk Q F u 1 L b) := by
  classical
  intro A hA x hx
  obtain ⟨σ, hσ, haσ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1
  obtain ⟨g, hg, hsheet⟩ := (Finset.mem_filter.mp hσ).2
  have hstab := (hnf.2.2 x.pt).mp (hfix A hA x hx)
  have hinv := parabolic_fixes Q L hstab.1 ((F16.parabolic Q.cs ↑L).inv_mem hg)
  calc
    x.pt = grp Q g⁻¹ x.pt := hinv.symm
    _ = grp Q g⁻¹ (grp Q (g * b) (xv Q.chi x.root)) :=
      congrArg (grp Q g⁻¹) (hsheet A haσ x hx)
    _ = grp Q (g⁻¹ * (g * b)) (xv Q.chi x.root) := by simp only [grp, map_mul] <;> rfl
    _ = grp Q b (xv Q.chi x.root) := by simp

theorem negative_simple_face (f : Finset (Q.B →₀ ℝ))
    (hf : ∀ a ∈ f, ∃ i, a = -simpleRoot i) : f ∈ gammaC Q.chi := by
  classical
  apply (F44.Bridge.mem_gammaC_iff _ _).mpr
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := hf a ha
    exact F44.Vert.neg_simpleRoot_mem_aPos Q.cs i
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := hf a ha
    obtain ⟨j, rfl⟩ := hf b hb
    have hij : i ≠ j := by rintro rfl; exact hab rfl
    refine ⟨0, i, rfl, ?_⟩
    simp [simpleRoot, hij, Ne.symm hij]

/-- A common sheet for the negative atoms suffices to make their union a face of the member. -/
theorem A_face_of_common_sheet (w : Q.G) (hS : InSheet Q w (Ablk Q F u 1 L b)) :
    Ablk Q F u 1 L b ∈ piece Q (some F) u 1 := by
  classical
  let A := Ablk Q F u 1 L b
  let V := A.biUnion AtomOf.val
  let rootsOf := V.image CPFVtx.root
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro a han
    obtain ⟨σ, hσ, ha⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp han).1
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).1
    exact Finset.mem_powerset.mp hm ha
  · have hf : rootsOf ∈ gammaC Q.chi := by
      apply negative_simple_face
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨k, _, hk⟩ := ((Finset.mem_filter.mp hm).2 : IsNAtom Q F m).2 x hxm
      exact ⟨k, hk⟩
    have hcoord (x : CPFVtx Q.B) (hx : x ∈ V) :
        (⟨x.root, grp Q w (xv Q.chi x.root)⟩ : CPFVtx Q.B) = x := by
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
      cases x with
      | mk r y => simp only [CPFVtx.mk.injEq, true_and]; exact (hS m hm _ hxm).symm
    change V ∈ cpf Q.cs Q.chi
    apply (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mpr
    refine ⟨rootsOf, hf, w, fun x => ⟨fun hx => ⟨x.root, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hcoord x hx⟩, ?_⟩⟩
    rintro ⟨r, hr, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    change (⟨y.root, grp Q w (xv Q.chi y.root)⟩ : CPFVtx Q.B) ∈ V
    rw [hcoord y hy]
    exact hy

/-- In untwisted normal form the full set of negative atoms is a face. -/
theorem negative_face (hnf : IsNF Q L u 1) :
    Ablk Q F u 1 L b ∈ piece Q (some F) u 1 := by
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b)
  exact A_face_of_common_sheet Q F u L b b (common_sheet_of_fixed_N Q F u L b hnf hfix)

/-- Identify the ambient link in the orbit complex before passing to the parabolic. -/
theorem negative_link (hnf : IsNF Q L u 1) :
    link (piece Q (some F) u 1) (Ablk Q F u 1 L b) =
    orbitC (link (cpf Q.cs Q.chi) ((Ablk Q F u 1 L b).biUnion AtomOf.val)) (pieceT Q (some F) u 1) :=
  F43.link_orbitC _ _ (F16.cpf_isComplex Q.cs Q.chi) _ (negative_face Q F u L b hnf)

noncomputable abbrev underlying (σ : Finset (AtomOf (CPFVtx Q.B))) := σ.biUnion AtomOf.val

theorem sheet_at {s : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : InSheet Q s σ)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : x.pt = grp Q s (xv Q.chi x.root) := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  exact hs a ha _ hx

theorem cpf_union {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1) :
    underlying Q σ ∈ cpf Q.cs Q.chi := by
  classical
  exact (Finset.mem_filter.mp hk).2

theorem partner_mem {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : pieceT Q (some F) u 1 x ∈ underlying Q σ := by
  classical
  have hs := Finset.mem_image_of_mem (fun T => T.biUnion AtomOf.val) hk
  unfold piece at hs
  rw [(F16.orbitC_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)).1] at hs
  have h := (Finset.mem_filter.mp hs).2
  change (underlying Q σ).image (pieceT Q (some F) u 1) = underlying Q σ at h
  rw [← h]
  exact Finset.mem_image_of_mem _ hx

theorem nfree_excludes_N_label {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) :
    ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k := by
  classical
  rintro ⟨k,hj,hr⟩
  obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hσ
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hu
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 hA
  obtain ⟨a,ha,hAtom⟩ := Finset.mem_map.mp has
  have he : a = A.val := congrArg AtomOf.val hAtom
  rw [← he] at hxA
  obtain ⟨haY,hane,hainv,hmin⟩ := Finset.mem_filter.mp ha
  have htx : pieceT Q (some F) u 1 x ∈ a := by
    rw [← hainv]
    exact Finset.mem_image_of_mem _ hxA
  have hfx := F16.cpf_root_injOn Q.cs Q.chi a haY _ htx x hxA (fixed_N_label Q F u k hj x hr)
  have hsing : ({x} : Finset (CPFVtx Q.B)) = a := hmin _ ((F16.cpf_isComplex Q.cs Q.chi).2 a haY _
        (Finset.singleton_subset_iff.mpr hxA)) (Finset.singleton_subset_iff.mpr hxA)
        (Finset.singleton_nonempty _) (by simp [hfx])
  apply hn A hA
  rw [IsNAtom, ← he, ← hsing]
  exact ⟨Finset.singleton_nonempty _,fun y hy => (Finset.mem_singleton.mp hy) ▸ ⟨k,hj,hr⟩⟩

noncomputable def jWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod true

theorem frame_complement : cw Q * jWord Q F * (cw Q)⁻¹ = complementWord Q F := by
  have h := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hinv : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_left h
  cases F <;> simp [cw, jWord, complementWord, hinv, h]

noncomputable def negativeTypes : Finset Q.B := by
  classical
  exact Finset.univ.filter (fun i => ∃ A ∈ Ablk Q F u 1 L b, HasType Q A i)

theorem mem_negativeTypes (i : Q.B) :
    i ∈ negativeTypes Q F u L b ↔ ∃ A ∈ Ablk Q F u 1 L b, HasType Q A i := by
  classical
  simp [negativeTypes]

theorem neg_simple_inj {i j : Q.B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  by_contra hij
  have hh := congrArg (fun v : Q.B →₀ ℝ => v i) (neg_injective h)
  simp [simpleRoot, Ne.symm hij] at hh

noncomputable abbrev standardNegative (i : Q.B) : CPFVtx Q.B := ⟨-simpleRoot i,xv Q.chi (-simpleRoot i)⟩

theorem in_stab_negative {I : Finset Q.B} {h : Q.G} :
    h ∈ stabF Q.cs (I.image (standardNegative Q)) ↔
      ∀ i ∈ I, grp Q h (xv Q.chi (-simpleRoot i)) = xv Q.chi (-simpleRoot i) := by
  classical
  change (I.image (standardNegative Q)).image (act Q.cs h) = I.image (standardNegative Q) ↔ _
  constructor
  · intro he i hi
    have hx := Finset.mem_image_of_mem (act Q.cs h) (Finset.mem_image_of_mem (standardNegative Q) hi)
    rw [he] at hx
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hx
    have hji : j = i := neg_simple_inj Q (congrArg CPFVtx.root hij)
    subst j
    exact (congrArg CPFVtx.pt hij).symm
  · intro hf
    have hfix (x) (hx : x ∈ I.image (standardNegative Q)) : act Q.cs h x = x := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact congrArg (CPFVtx.mk (-simpleRoot i)) (hf i hi)
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rwa [hfix _ hy]
    · intro hx
      exact Finset.mem_image.mpr ⟨x,hx,hfix x hx⟩

theorem negative_stabilizer (I : Finset Q.B) :
    stabF Q.cs (I.image (standardNegative Q)) =
      (parabolic Q.cs (↑I)ᶜ).map (MulAut.conj (cw Q)).toMonoidHom := by
  classical
  obtain ⟨ω,hω⟩ := F20.Glue.exists_isFundamentalWeights Q.cs
  have hw : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  ext v
  rw [in_stab_negative,F49.OptStab.mem_map_conj]
  change _ ↔ _ ∈ F20.parabolic Q.cs (↑I : Set Q.B)ᶜ
  rw [← F20.Glue.fixer_fundamentalWeights Q.cs hω (↑I : Set Q.B) _]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  change _ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs ((cw Q)⁻¹*v*cw Q) (ω i) = ω i
  rw [F49.OptStab.fix_conj_iff]
  unfold cw
  change F16.CoxeterSystem.geometricRepresentation Q.cs v (xv Q.chi (-simpleRoot i)) = _ ↔ _
  cases hi : Q.chi.colour i with
  | false =>
    rw [F49.OptStab.xv_white Q.cs Q.chi ω hw i hi,
      ← F44.Orth.prod_weight_eq Q.cs Q.chi hw hi, F49.OptStab.fix_smul_iff Q.cs v _ (by norm_num)]
  | true =>
    have hn : Q.chi.colour i ≠ false := by simp [hi]
    rw [F49.OptStab.xv_black Q.cs Q.chi ω hw i hi,
      F49.OptStab.fix_smul_iff Q.cs v _ (by norm_num)]
    change _ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs v
      (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω i)) = _
    rw [F44.Orth.prod_weight_ne Q.cs Q.chi hw hn]

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M

noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem form_nonneg {a x : Q.B →₀ ℝ} (ha : F8.IsNonneg a)
    (hx : x ∈ F8.closedChamber Q.M) : 0 ≤ form Q a x := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M a x
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hx k))

theorem chamber_le {x y : Q.B →₀ ℝ}
    (hx : x ∈ F8.closedChamber Q.M) (hy : y ∈ F8.closedChamber Q.M) (v : Q.G) :
    form Q (vec Q v y) x ≤ form Q y x := by
  suffices H : ∀ n w, Q.cs.length w = n → form Q (vec Q w y) x ≤ form Q y x by
    exact H _ v rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl := Q.cs.length_eq_zero_iff.mp hw
    simp [vec,grp]
  | succ n ih =>
    intro w hw
    obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one (show w ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hw; omega)
    let p := w * Q.cs.simple i
    have hp : Q.cs.length p + 1 = Q.cs.length w := Q.cs.isRightDescent_iff.mp hi
    have he : p * Q.cs.simple i = w := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_right]
    have hnn := F8.nonneg_of_length_lt Q.cs p i (show Q.cs.length p < Q.cs.length (p * Q.cs.simple i) by
      rw [he]; omega)
    have hco := form_nonneg Q hnn hx
    have hval := ih p (by omega)
    rw [← he]
    change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs (p * Q.cs.simple i) y) x ≤ _
    rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,map_sub,map_smul]
    unfold form
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hy i)) hco)).trans hval

theorem form_move (g : Q.G) (a b : Q.B →₀ ℝ) :
    form Q (vec Q g⁻¹ a) b = form Q a (vec Q g b) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs g (vec Q g⁻¹ a) b
  change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs g
    (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ a)) (vec Q g b) = _ at h
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

/-- Two vectors on the same side of each reflecting hyperplane maximize their
pairing at the identity, including points on the hyperplanes. -/
theorem aligned_le {x y : Q.B →₀ ℝ}
    (h : ∀ a ∈ roots Q.cs, 0 ≤ form Q a x * form Q a y) (g : Q.G) :
    form Q (vec Q g y) x ≤ form Q y x := by
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs (x+y)
  have hboth (i : Q.B) : 0 ≤ form Q (simpleRoot i) (vec Q w x) ∧
      0 ≤ form Q (simpleRoot i) (vec Q w y) := by
    have hsum := hw i
    change 0 ≤ form Q (simpleRoot i) (grp Q w (x+y)) at hsum
    rw [map_add,map_add] at hsum
    have hs := h (vec Q w⁻¹ (simpleRoot i)) ⟨w⁻¹,i,rfl⟩
    rw [form_move,form_move] at hs
    rcases (mul_nonneg_iff.mp hs) with h | h
    · exact h
    · constructor <;> linarith [h.1,h.2]
  have hh := chamber_le Q (fun i => (hboth i).1) (fun i => (hboth i).2) (w*g*w⁻¹)
  have he : vec Q (w*g*w⁻¹) (vec Q w y) = vec Q w (vec Q g y) := by
    simp only [vec,grp,map_mul,Module.End.mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [he] at hh
  simpa only [form,vec,grp,F16.Glue.geometricForm_geometricRepresentation] using hh

/-- Comparing two vectors under a point stabilizer only requires consistent
signs on the roots orthogonal to the fixed point. -/
theorem stabilizer_pairing_le (a x y : Q.B →₀ ℝ) (g : Q.G) (hg : vec Q g a = a)
    (h : ∀ r ∈ roots Q.cs, form Q r a = 0 → 0 ≤ form Q r x * form Q r y) :
    form Q (vec Q g y) x ≤ form Q y x := by
  classical
  letI := Fintype.ofFinite Q.G
  let root (p : Q.G × Q.B) := vec Q p.1 (simpleRoot p.2)
  let bound (r : Q.B →₀ ℝ) := (|form Q r x| + |form Q r y| + 1) / |form Q r a|
  let c : ℝ := 1 + ∑ p : Q.G × Q.B, bound (root p)
  have hb (p : Q.G × Q.B) : 0 ≤ bound (root p) := by dsimp [bound]; positivity
  have hc (p : Q.G × Q.B) : bound (root p) < c := by
    have hh := Finset.single_le_sum (f := fun j => bound (root j)) (fun j _ => hb j) (Finset.mem_univ p)
    dsimp only [c]
    linarith
  have halign : ∀ r ∈ roots Q.cs, 0 ≤ form Q r (c • a + x) * form Q r (c • a + y) := by
    intro r hr
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases hzero : form Q r a = 0
    · simpa only [hzero,mul_zero,zero_add] using (h r hr hzero)
    obtain ⟨w,i,hw⟩ := hr
    have hh := hc (w,i)
    change bound (vec Q w (simpleRoot i)) < c at hh
    change vec Q w (simpleRoot i) = r at hw
    rw [hw] at hh
    have hs := (div_lt_iff₀ (abs_pos.mpr hzero)).mp hh
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · rw [abs_of_neg hneg] at hs
      apply mul_nonneg_of_nonpos_of_nonpos <;>
        linarith [le_abs_self (form Q r x),le_abs_self (form Q r y),abs_nonneg (form Q r x),abs_nonneg (form Q r y)]
    · rw [abs_of_pos hpos] at hs
      apply mul_nonneg <;>
        linarith [neg_abs_le (form Q r x),neg_abs_le (form Q r y),abs_nonneg (form Q r x),abs_nonneg (form Q r y)]
  have hh := aligned_le Q halign g
  have hx := F16.Glue.geometricForm_geometricRepresentation Q.cs g y a
  change form Q (vec Q g y) (vec Q g a) = form Q y a at hx
  rw [hg] at hx
  have hgy : vec Q g (c • a + y) = c • a + vec Q g y := by
    change grp Q g (c • a + y) = _
    rw [map_add,map_smul,show grp Q g a = a from hg]
  rw [hgy] at hh
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hh
  dsimp only [form] at hx
  change F16.CoxeterMatrix.geometricForm Q.M (vec Q g y) x ≤ _
  unfold form at hh
  rw [hx] at hh
  linarith

theorem vec_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    vec Q (g*h) v = vec Q g (vec Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

theorem vec_inv (g : Q.G) (v : Q.B →₀ ℝ) : vec Q g⁻¹ (vec Q g v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g v

theorem jWord_sq : jWord Q F * jWord Q F = 1 := by
  cases F <;> exact F44.Bridge.prod_mul_self Q.cs Q.chi _

/-- On a B-face the colour product carries the transverse chamber vector to a
point in the orbit of its pointwise label stabilizer. -/
theorem colour_stabilizer_orbit (hnf : IsNF Q L u 1) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Mblk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hE : ∀ g ∈ parabolic Q.cs ↑L, vec Q g E = E) :
    ∃ t : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q t (lam Q x.root) = lam Q x.root) ∧
      vec Q t (vec Q z⁻¹ E) = vec Q (jWord Q F) (vec Q z⁻¹ E) := by
  classical
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
  obtain ⟨g₀,hg₀,hz₀⟩ := hz.1
  let s := g*b
  let p := s*cw Q
  let t := p⁻¹*u*p
  have hc : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hci : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left hc
  have hlam (a) : vec Q p (lam Q a) = vec Q s (xv Q.chi a) := by
    change vec Q (s*cw Q) (vec Q (cw Q) (xv Q.chi a)) = _
    rw [← vec_mul, mul_assoc,hc,mul_one]
  have hjlam (a) : vec Q p (vec Q (jWord Q F) (lam Q a)) =
        vec Q s (vec Q (complementWord Q F) (xv Q.chi a)) := by
    change vec Q (s*cw Q) (vec Q (jWord Q F) (vec Q (cw Q) _)) = _
    rw [← frame_complement Q F,hci,← vec_mul,← vec_mul,← vec_mul]
    simp only [mul_assoc]
  have ht (a) (ha : a ∈ σ) (x) (hx : x ∈ a.val) :
      vec Q t (lam Q x.root) = vec Q (jWord Q F) (lam Q x.root) := by
    have hx' : x ∈ underlying Q σ := Finset.mem_biUnion.mpr ⟨a,ha,hx⟩
    have hB := B_partner Q F u x (F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u hk) hx')
      (nfree_excludes_N_label Q F u L b hs hx')
    have hp := sheet_at Q hsh (partner_mem Q F u hk hx')
    rw [hB.2,map_neg] at hp
    have he := neg_injective (hB.1.symm.trans hp)
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs p
    change vec Q p (vec Q t _) = vec Q p (vec Q (jWord Q F) _)
    rw [← vec_mul,show p*t = u*p by dsimp [t]; group, vec_mul,hlam,hjlam]
    exact (congrArg (vec Q u) (hsh a ha x hx).symm).trans he
  have hpz : p = (g*g₀⁻¹)*z := by dsimp [p,s]; rw [hz₀]; group
  have hEq : vec Q z⁻¹ E = vec Q p⁻¹ E := by
    rw [hpz,mul_inv_rev,vec_mul]
    have hgg : (g*g₀⁻¹)⁻¹ ∈ parabolic Q.cs ↑L :=
      (parabolic Q.cs ↑L).inv_mem ((parabolic Q.cs ↑L).mul_mem hg ((parabolic Q.cs ↑L).inv_mem hg₀))
    rw [hE _ hgg]
  refine ⟨jWord Q F * t,?_,?_⟩
  · intro a ha x hx
    rw [vec_mul,ht a ha x hx, ← vec_mul,jWord_sq]
    exact F16.Glue.geometricRepresentation_one_apply _ _
  · rw [hEq,vec_mul]
    congr 1
    rw [← vec_mul,show t*p⁻¹ = p⁻¹*u by dsimp [t]; group,vec_mul,hE u hnf.2.1]

/-- A positive root sent to the negative cone gives a strict length decrease
under right multiplication by its reflection. -/
theorem reflection_shortens (w : Q.G) (k : Q.B)
    (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k)))) :
    Q.cs.length (z * (w * Q.cs.simple k * w⁻¹)) < Q.cs.length z := by
  let α := grp Q w (simpleRoot k)
  let t := w * Q.cs.simple k * w⁻¹
  have hr : α ∈ roots Q.cs := ⟨w,k,rfl⟩
  have hT : F8.TitsFacts Q.cs :=
    ⟨fun w i h => F8.nonneg_of_length_lt Q.cs w i h,
      fun w i h => F8.nonpos_of_length_gt Q.cs w i h, F8.root_nonneg_or_nonpos Q.cs⟩
  suffices H : ∀ n v, Q.cs.length v = n → F8.IsNonpos (grp Q v α) →
      Q.cs.length (v*t) < Q.cs.length v by exact H _ z rfl hn
  intro n
  induction n with
  | zero =>
    intro v hv hnv
    obtain rfl := Q.cs.length_eq_zero_iff.mp hv
    have hα : F8.IsNonpos α := by simpa only [grp,map_one,Module.End.one_apply] using hnv
    exact False.elim ((F8.root_nonneg_or_nonpos Q.cs α hr).2 ⟨hp,hα⟩)
  | succ n ih =>
    intro v hv hnv
    obtain ⟨i,hi⟩ := Q.cs.exists_leftDescent_of_ne_one (show v ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hv; omega)
    let p := Q.cs.simple i * v
    have hpv : Q.cs.length p + 1 = Q.cs.length v := Q.cs.isLeftDescent_iff.mp hi
    have hvp : Q.cs.simple i * p = v := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_left]
    have hpr := F16.Glue.geometricRepresentation_mem_roots Q.cs p hr
    by_cases he : grp Q p α = simpleRoot i
    · have he' : F16.CoxeterSystem.geometricRepresentation Q.cs (p*w) (simpleRoot k) =
          F16.CoxeterSystem.geometricRepresentation Q.cs 1 (simpleRoot i) := by
        rw [F16.Glue.geometricRepresentation_mul_apply,map_one,Module.End.one_apply]
        exact he
      have het := F16.Glue.conj_eq_of_root_eq Q.cs he'
      have hcon : p*t*p⁻¹ = Q.cs.simple i := by simpa [t,mul_assoc] using het
      have heq : v*t = p := by
        calc v*t = Q.cs.simple i * (p*t*p⁻¹) * p := by rw [← hvp]; group
             _ = p := by rw [hcon,mul_assoc,Q.cs.simple_mul_simple_cancel_left]
      rw [heq]
      omega
    · have hnegp : F8.IsNonpos (grp Q p α) := by
        rcases (F8.root_nonneg_or_nonpos Q.cs _ hpr).1 with hnn | hh
        · have hh := (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i ⟨hpr,hnn⟩ he).1.2
          change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i)
            (F16.CoxeterSystem.geometricRepresentation Q.cs p α)) at hh
          rw [← F16.Glue.geometricRepresentation_mul_apply,hvp] at hh
          exact False.elim ((F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs v hr)).2 ⟨hh,hnv⟩)
        · exact hh
      have hlt := ih p (by omega) hnegp
      have hle := Q.cs.length_mul_le (Q.cs.simple i) (p*t)
      rw [← mul_assoc,hvp,Q.cs.length_simple] at hle
      omega

theorem old_of_orthogonal_inversion {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (w : Q.G) (k : Q.B) (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k))))
    (hortho : ∀ a ∈ σ, ∀ x ∈ a.val,
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot k)) (lam Q x.root) = 0) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  apply old_of_shorter_frame Q F u L tb b z hs ho hz (w * Q.cs.simple k * w⁻¹)
    (reflection_shortens Q z w k hp hn)
  intro a ha x hx
  have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  have hf : grp Q (w * Q.cs.simple k * w⁻¹) (lam Q x.root) = lam Q x.root := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_conj_apply]
    have hh := hortho a ha x hx
    unfold grp at hh
    rw [hh]
    simp
  have hh := (F49.OptStab.fix_conj_iff Q.cs (cw Q) (w * Q.cs.simple k * w⁻¹) (xv Q.chi x.root)).2 hf
  simpa only [grp,hc] using hh

theorem stabilizer_weight_le (U : Submodule ℝ (Q.B →₀ ℝ)) (q : Q.B →₀ ℝ)
    (g : Q.G) (hg : ∀ x ∈ U, vec Q g x = x)
    (hcone : ∀ r ∈ positiveRoots Q.cs, (∀ x ∈ U, form Q r x = 0) → 0 ≤ form Q r q)
    (ω : Q.B → Q.B →₀ ℝ)
    (hw : ∀ i j, form Q (simpleRoot j) (ω i) = if j = i then 1 else 0) (i : Q.B) :
    form Q (vec Q g q) (ω i) ≤ form Q q (ω i) := by
  obtain ⟨a,ha,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  apply stabilizer_pairing_le Q a (ω i) q g (hg a ha)
  have H (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) (hra : form Q r a = 0) :
      0 ≤ form Q r (ω i) * form Q r q := by
    apply mul_nonneg
    · rw [F44.Orth.form_weight hw]
      exact hr.2 i
    · apply hcone r hr
      obtain ⟨w,j,he⟩ := hr.1
      let t := w * Q.cs.simple j * w⁻¹
      have hact (x : Q.B →₀ ℝ) : vec Q t x = x - (2 * form Q r x) • r := by
        change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple j*w⁻¹) _ = _
        rw [F16.Glue.geometricRepresentation_conj_apply,he]
      have hh := hgen t ⟨w,j,rfl⟩ (by change vec Q t a = a; rw [hact,hra]; simp)
      intro x hx
      have he' := hh x hx
      change vec Q t x = x at he'
      rw [hact,sub_eq_self] at he'
      have hmul := (smul_eq_zero.mp he').resolve_right (F16.Glue.root_ne_zero Q.cs hr.1)
      linarith
  intro r hr h0
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with hrp | hrn
  · exact H _ ⟨hr,hrp⟩ h0
  · have hneg : -r ∈ positiveRoots Q.cs :=
      ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr,fun j => neg_nonneg.mpr (hrn j)⟩
    have hh := H _ hneg (by simp [form,h0,show F16.CoxeterMatrix.geometricForm Q.M r a = 0 from h0])
    simpa only [form,map_neg,LinearMap.neg_apply,neg_mul_neg] using hh

theorem parabolic_vector :
    ∃ E : Q.B →₀ ℝ, E ∈ F8.closedChamber Q.M ∧
      ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let E := ∑ i ∈ (Finset.univ \ L), ω i
  have hE (j : Q.B) : form Q (simpleRoot j) E = if j ∈ L then 0 else 1 := by
    dsimp only [E]
    rw [map_sum]
    simp only [hw]
    by_cases hj : j ∈ L <;> simp [hj]
  have hc : E ∈ F8.closedChamber Q.M := by
    intro j
    change 0 ≤ form Q (simpleRoot j) E
    rw [hE]
    split <;> norm_num
  refine ⟨E,hc,fun g => ?_⟩
  have he : F9.wallIndices Q.M E = (↑L : Set Q.B) := by
    ext j
    change form Q (simpleRoot j) E = 0 ↔ j ∈ L
    rw [hE]
    by_cases hj : j ∈ L <;> simp [hj]
  have hh := F9.Glue.fix_iff_mem_parabolic Q.cs hc g
  rwa [he] at hh

theorem descent_pairing_neg (hz : IsBlockMin Q L b z) {k : Q.B} (hk : DR Q z k)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    form Q (simpleRoot k) (vec Q z⁻¹ E) < 0 := by
  have he : form Q (vec Q z (simpleRoot k)) E = form Q (simpleRoot k) (vec Q z⁻¹ E) := by
    simpa only [inv_inv] using form_move Q z⁻¹ (simpleRoot k) E
  rw [← he]
  have hh := F8.CH.form_nonpos_of_isNonpos (F8.nonpos_of_length_gt Q.cs z k hk) hc
  refine lt_of_le_of_ne hh ?_
  intro hzero
  let t := z * Q.cs.simple k * z⁻¹
  have ht : t ∈ parabolic Q.cs ↑L := (hE t).mp (by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (z*Q.cs.simple k*z⁻¹) E = E
    rw [F16.Glue.geometricRepresentation_conj_apply]
    unfold form vec grp at hzero
    rw [hzero]; simp)
  obtain ⟨g,hg,heq⟩ := hz.1
  have ht' : t*g ∈ parabolic Q.cs ↑L := (parabolic Q.cs ↑L).mul_mem ht hg
  have hle : kap Q L b ≤ Q.cs.length (z*Q.cs.simple k) := by
    apply Nat.sInf_le
    refine ⟨t*g,ht',?_⟩
    have he' : t*g*b*cw Q = z*Q.cs.simple k := by
      calc t*g*b*cw Q = t*z := by rw [heq]; group
           _ = _ := by dsimp [t]; group
    rw [he']
  change Q.cs.length (z*Q.cs.simple k) < Q.cs.length z at hk
  rw [← hz.2] at hle
  omega

noncomputable def labelSpan (σ : Finset (AtomOf (CPFVtx Q.B))) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ {y | ∃ a ∈ σ, ∃ x ∈ a.val, lam Q x.root = y}

theorem fix_labels_span {σ : Finset (AtomOf (CPFVtx Q.B))} {g : Q.G}
    (h : ∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) :
    ∀ v ∈ labelSpan Q σ, vec Q g v = v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,y,hy,rfl⟩ := hx
    exact h a ha y hy
  | zero => exact map_zero _
  | add x y _ _ hx hy => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | smul c x _ hx => exact (map_smul _ _ _).trans (congrArg (c • ·) hx)

def chamberOn (U : Submodule ℝ (Q.B →₀ ℝ)) (q : Q.B →₀ ℝ) : Prop :=
  ∀ r ∈ positiveRoots Q.cs, (∀ x ∈ U, form Q r x = 0) → 0 ≤ form Q r q

theorem new_chamber (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hu : σ ∈ Ublk Q F u 1 L b) (hnew : σ ∉ Kbefore Q F u 1 L tb b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M) : chamberOn Q (labelSpan Q σ) (vec Q z⁻¹ E) := by
  intro r hr horth
  obtain ⟨w,i,he⟩ := hr.1
  have hzr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hr.1
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hzr).1 with hp | hn
  · have he' := form_move Q z⁻¹ r E
    rw [inv_inv] at he'
    exact he' ▸ form_nonneg Q hp hc
  · apply False.elim
    apply hnew
    apply old_of_orthogonal_inversion Q F u L tb b z hu ho hz w i
    · change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i))
      rw [he]
      exact hr.2
    · change F8.IsNonpos (grp Q z (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i)))
      rwa [he]
    · intro a ha x hx
      change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i)) _ = 0
      rw [he]
      exact horth _ (Submodule.subset_span (show lam Q x.root ∈ {y | ∃ a ∈ σ, ∃ v ∈ a.val, lam Q v.root = y}
        from ⟨a,ha,x,hx,rfl⟩))

theorem chamber_unique {U : Submodule ℝ (Q.B →₀ ℝ)} {q q' : Q.B →₀ ℝ}
    {g : Q.G} (hg : ∀ x ∈ U, vec Q g x = x) (h : q' = vec Q g q)
    (hq : chamberOn Q U q) (hq' : chamberOn Q U q') : q' = q := by
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hginv (x) (hx : x ∈ U) : vec Q g⁻¹ x = x := by
    have hh := vec_inv Q g x
    rwa [hg x hx] at hh
  have h' : vec Q g⁻¹ q' = q := by rw [h,vec_inv]
  ext i
  have h₁ := stabilizer_weight_le Q U q g hg hq ω hw i
  have h₂ := stabilizer_weight_le Q U q' g⁻¹ hginv hq' ω hw i
  rw [← h] at h₁
  rw [h'] at h₂
  change F16.CoxeterMatrix.geometricForm Q.M q' (ω i) ≤ F16.CoxeterMatrix.geometricForm Q.M q (ω i) at h₁
  change F16.CoxeterMatrix.geometricForm Q.M q (ω i) ≤ F16.CoxeterMatrix.geometricForm Q.M q' (ω i) at h₂
  simpa only [F44.Orth.form_weight hw] using le_antisymm h₁ h₂

theorem exists_min_frame : ∃ z, IsBlockMin Q L b z := by
  let S : Set ℕ := {n | ∃ g ∈ parabolic Q.cs ↑L, Q.cs.length (g*b*cw Q) = n}
  have hS : S.Nonempty := ⟨_,1,(parabolic Q.cs ↑L).one_mem,rfl⟩
  obtain ⟨g,hg,hl⟩ := Nat.sInf_mem hS
  exact ⟨_,⟨g,hg,rfl⟩,hl⟩

theorem sheet_vector {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L)
    (hz : IsBlockMin Q L b z) (E : Q.B →₀ ℝ) (hE : ∀ h ∈ parabolic Q.cs ↑L, vec Q h E = E) :
    vec Q z⁻¹ E = vec Q (g*b*cw Q)⁻¹ E := by
  obtain ⟨h,hh,rfl⟩ := hz.1
  simp only [mul_inv_rev,vec_mul,hE g⁻¹ ((parabolic Q.cs ↑L).inv_mem hg),hE h⁻¹ ((parabolic Q.cs ↑L).inv_mem hh)]

/-- Newness is independent of ties in the block order. It says precisely that
the transverse vector lies in the chamber for the roots orthogonal to the face labels. -/
theorem new_iff_chamber (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M) (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    σ ∉ Kbefore Q F u 1 L tb b ↔ chamberOn Q (labelSpan Q σ) (vec Q z⁻¹ E) := by
  classical
  refine ⟨fun h => new_chamber Q F u L tb b z ho hz hσ h E hc,?_⟩
  intro hdom hold
  let pool := @Finset.univ Q.G (Fintype.ofFinite Q.G)
  have hm (g : Q.G) : g ∈ pool := @Finset.mem_univ Q.G (Fintype.ofFinite Q.G) g
  let blocks := pool.filter (fun v => σ ∈ Ublk Q F u 1 L v)
  have hne : blocks.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hm _,hσ⟩⟩
  obtain ⟨b',hb',hmin⟩ := Finset.exists_min_image blocks tb hne
  have hσ' : σ ∈ Ublk Q F u 1 L b' := (Finset.mem_filter.mp hb').2
  have hearly : tb b' < tb b := by
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp hold
    exact (hmin _ (Finset.mem_filter.mpr ⟨hm _,Finset.mem_filter.mpr ⟨hk,hB⟩⟩)).trans_lt hw
  have hnew : σ ∉ Kbefore Q F u 1 L tb b' := by
    intro hh
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp hh
    exact (not_lt_of_ge (hmin _ (Finset.mem_filter.mpr ⟨hm _,Finset.mem_filter.mpr ⟨hk,hB⟩⟩))) hw
  obtain ⟨z',hz'⟩ := exists_min_frame Q L b'
  have hdom' := new_chamber Q F u L tb b' z' ho hz' hσ' hnew E hc
  obtain ⟨_,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  obtain ⟨_,g',hg',hs'⟩ := Finset.mem_filter.mp hσ'
  let s := g*b*cw Q
  let s' := g'*b'*cw Q
  have hq := sheet_vector Q L b z hg hz E (fun v hv => (hE v).2 hv)
  have hq' := sheet_vector Q L b' z' hg' hz' E (fun v hv => (hE v).2 hv)
  change vec Q z⁻¹ E = vec Q s⁻¹ E at hq
  change vec Q z'⁻¹ E = vec Q s'⁻¹ E at hq'
  rw [hq] at hdom
  rw [hq'] at hdom'
  let t := s'⁻¹*s
  have hcc : cw Q*cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hshift (k : Q.G) (a : Q.B →₀ ℝ) : vec Q (k*cw Q) (lam Q a) = vec Q k (xv Q.chi a) := by
    change vec Q (k*cw Q) (vec Q (cw Q) _) = _
    rw [← vec_mul,mul_assoc,hcc,mul_one]
  have ht : ∀ a ∈ σ, ∀ x ∈ a.val, vec Q t (lam Q x.root) = lam Q x.root := by
    intro a ha x hx
    have he : vec Q s (lam Q x.root) = vec Q s' (lam Q x.root) :=
      (hshift _ _).trans ((hs a ha x hx).symm.trans ((hs' a ha x hx).trans (hshift _ _).symm))
    dsimp only [t]
    rw [vec_mul,he,vec_inv]
  have heq : vec Q s'⁻¹ E = vec Q t (vec Q s⁻¹ E) := by
    rw [← vec_mul,show t*s⁻¹ = s'⁻¹ by dsimp [t]; group]
  have hsame := chamber_unique Q (fix_labels_span Q ht) heq hdom hdom'
  have hfix : vec Q (s'*s⁻¹) E = E := by
    rw [vec_mul,← hsame]
    exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs s' E
  let P := parabolic Q.cs (↑L : Set Q.B)
  have hsg := (hE _).1 hfix
  have hgrp : b'*b⁻¹ = g'⁻¹*(s'*s⁻¹)*g := by dsimp [s',s]; group
  have hb : tb b = tb b' := (ho.1 _ _).2 (by rw [hgrp]; exact P.mul_mem (P.mul_mem (P.inv_mem hg') hsg) hg)
  omega

/-- Newness is equivalent to coordinatewise maximality in the pointwise
stabilizer orbit of the face labels. This version compares product blocks
without making any choice of an ordering of ties. -/
theorem new_iff_stabilizer_max (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    let q := vec Q z⁻¹ E
    σ ∉ Kbefore Q F u 1 L tb b ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g q) i ≤ q i := by
  classical
  let q := vec Q z⁻¹ E
  dsimp only
  rw [new_iff_chamber Q F u L tb b z ho hz hσ E hc hE]
  constructor
  · intro h g hg i
    obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
    have hs := stabilizer_weight_le Q (labelSpan Q σ) q g (fix_labels_span Q hg) h ω hw i
    change F16.CoxeterMatrix.geometricForm Q.M (vec Q g q) (ω i) ≤
      F16.CoxeterMatrix.geometricForm Q.M q (ω i) at hs
    simpa only [F44.Orth.form_weight hw] using hs
  · intro hm r hr hrow
    obtain ⟨w,k,he⟩ := hr.1
    let g := w*Q.cs.simple k*w⁻¹
    have ha (x : Q.B →₀ ℝ) : vec Q g x = x - (2 * form Q r x) • r := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple k*w⁻¹) _ = _
      rw [F16.Glue.geometricRepresentation_conj_apply,he]
    have hg : ∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root := by
      intro a h x hx
      have hr₀ := hrow (lam Q x.root) (Submodule.subset_span (show lam Q x.root ∈
        {y | ∃ b ∈ σ, ∃ v ∈ b.val, lam Q v.root = y} from ⟨a,h,x,hx,rfl⟩))
      rw [ha,hr₀]
      simp
    obtain ⟨i,hi⟩ : ∃ i, 0 < r i := by
      by_contra! h
      exact F16.Glue.root_ne_zero Q.cs hr.1 (Finsupp.ext (fun i =>
        le_antisymm (h i) (hr.2 i)))
    have h := hm g hg i
    change (vec Q g q) i ≤ q i at h
    rw [ha] at h
    change q i - (2 * form Q r q) * r i ≤ q i at h
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos (show 2 * form Q r q < 0 by linarith) hi]

theorem B_old_of_J_descent (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hJ : JDescent Q F 1 z) {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Mblk Q F u 1 L b) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  classical
  by_contra hnew
  obtain ⟨E,hc,hE⟩ := parabolic_vector Q L
  let q := vec Q z⁻¹ E
  let U := labelSpan Q σ
  obtain ⟨t,ht,hq⟩ := colour_stabilizer_orbit Q F u L b z hnf hz hs E (fun g hg => (hE g).2 hg)
  have htU := fix_labels_span Q ht
  have hdom := new_chamber Q F u L tb b z ho hz (Finset.mem_filter.mp hs).1 hnew E hc
  obtain ⟨k,hjk,hdk,_⟩ := hJ
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hle := stabilizer_weight_le Q U q t htU hdom ω hw k
  have hneg := descent_pairing_neg Q L b z hz hdk E hc hE
  have hjw : vec Q (jWord Q F) (ω k) = ω k - (2 : ℝ) • simpleRoot k := by
    cases F <;> exact F44.Orth.prod_weight_eq Q.cs Q.chi hw hjk
  change vec Q t q = vec Q (jWord Q F) q at hq
  rw [hq] at hle
  have hself := F44.Orth.form_selfAdj Q.cs (jWord_sq Q F) q (ω k)
  change form Q (vec Q (jWord Q F) q) (ω k) = form Q q (vec Q (jWord Q F) (ω k)) at hself
  rw [hself,hjw,map_sub,map_smul,smul_eq_mul] at hle
  have hsym : form Q q (simpleRoot k) = form Q (simpleRoot k) q := F16.Glue.geometricForm_comm _ _
  rw [hsym] at hle
  change form Q (simpleRoot k) q < 0 at hneg
  linarith

theorem negative_sheet (hnf : IsNF Q L u 1) {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L) :
    InSheet Q (g*b) (Ablk Q F u 1 L b) := by
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b)
  have hbase := common_sheet_of_fixed_N Q F u L b hnf hfix
  intro A hA x hx
  have h := parabolic_fixes Q L ((hnf.2.2 x.pt).mp (hfix A hA x hx)).1 hg
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs (g*b) _
  rw [F16.Glue.geometricRepresentation_mul_apply]
  change x.pt = grp Q g (grp Q b (xv Q.chi x.root))
  rw [← hbase A hA x hx]
  exact h.symm

theorem negative_compatible (hnf : IsNF Q L u 1)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    {x y : CPFVtx Q.B} (hx : x ∈ underlying Q (Ablk Q F u 1 L b)) (hy : y ∈ underlying Q σ)
    (hne : x.root ≠ y.root) : Compat Q.chi x.root y.root := by
  classical
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,hi,hroot⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hxa
  by_cases hn : ∃ j, InJ Q F j ∧ y.root = -simpleRoot j
  · obtain ⟨j,_,hj⟩ := hn
    rw [hroot,hj]
    apply F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi
    rintro rfl
    exact hne (hroot.trans hj.symm)
  let s := g*b
  have hnx := negative_sheet Q F u L b hnf hg a ha x hxa
  rw [hroot] at hnx
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b) a ha x hxa
  change grp Q u (Finsupp.mapDomain id x.pt) = x.pt at hfix
  rw [Finsupp.mapDomain_id] at hfix
  have hxfix : grp Q u (grp Q s (xv Q.chi (-simpleRoot i))) = grp Q s (xv Q.chi (-simpleRoot i)) := by
    rwa [← hnx]
  have hyv := F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u hk) hy
  obtain ⟨hpt,hlabel⟩ := B_partner Q F u y hyv hn
  have hsy := sheet_at Q hs hy
  have hst := sheet_at Q hs (partner_mem Q F u hk hy)
  have hb : grp Q u (grp Q s (xv Q.chi y.root)) =
      grp Q s (grp Q (complementWord Q F) (xv Q.chi y.root)) := by
    rw [← hsy]
    change grp Q u y.pt = grp Q (g*b) _
    rw [hlabel, map_neg] at hst
    exact neg_injective (hpt.symm.trans hst)
  rw [hroot]
  exact ⟨0,i,rfl,coefficient_zero Q F u i hi s y.root hxfix hb⟩

theorem labels_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image CPFVtx.root ∈ gammaC Q.chi := by
  classical
  obtain ⟨f,hf,w,h⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).mp hs
  have he : s.image CPFVtx.root = f := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r,hr,rfl⟩ := (h x).mp hx
      exact hr
    · intro ha
      exact Finset.mem_image.mpr ⟨_,(h _).mpr ⟨a,ha,rfl⟩,rfl⟩
  rwa [he]

theorem no_antipodes {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    {a : Q.B →₀ ℝ} (ha : a ∈ f) (hna : -a ∈ f) : False := by
  have hc := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  have hn (i : Q.B) (h₁ : -simpleRoot i ∈ f) (h₂ : simpleRoot i ∈ f) : False := by
    have hpos : simpleRoot i ∈ positiveRoots Q.cs := F8.Inv.simpleRoot_mem_positiveRoots Q.cs i
    have he := (F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi i hpos).mp
      (hc.2 _ h₁ _ h₂ (neg_simple_ne_simple Q i i))
    rw [F16.Glue.simpleRoot_apply_self] at he
    norm_num at he
  rcases (F44.Bridge.mem_aPos Q.cs a).mp (hc.1 ha) with hp | ⟨i,hi⟩
  · rcases (F44.Bridge.mem_aPos Q.cs (-a)).mp (hc.1 hna) with hnp | ⟨i,hi⟩
    · apply F16.Glue.root_ne_zero Q.cs hp.1
      ext i
      exact le_antisymm (neg_nonneg.mp (hnp.2 i)) (hp.2 i)
    · rw [neg_inj.mp hi] at ha hna
      exact hn i hna ha
  · rw [hi, neg_neg] at hna
    rw [hi] at ha
    exact hn i ha hna

theorem untwisted_twice {x : CPFVtx Q.B} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 (pieceT Q (some F) u 1 x) = act Q.cs u (act Q.cs u x) := by
  have ht (y : CPFVtx Q.B) : pieceT Q (some F) u 1 y = Fx Q.chi F (act Q.cs u y) := by
    have he : dact (1 : Equiv.Perm Q.B) y = y := by cases y; simp [dact]
    change Fx Q.chi F (act Q.cs u _) = _
    rw [he]
  rw [ht,ht]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  rw [(F44.jvtgt Q F).2.1 u _ ((F44.jvtgt Q F).1.1.mapsTo hy), (F44.jvtgt Q F).2.2 _ hy]

/-- A factor with trivial minus eigenspace has no nonempty B-only face. -/
theorem M_empty_faces_of_fixMinus (hm : FixTriv Q u 1 (-1)) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Mblk Q F u 1 L b) : σ = ∅ := by
  classical
  by_contra hne
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 ha)
  have he' : t = a.val := congrArg AtomOf.val he
  obtain ⟨x,hxt⟩ := (Finset.mem_filter.mp ht).2.1
  have hx : x ∈ underlying Q σ := Finset.mem_biUnion.mpr ⟨a,ha,he' ▸ hxt⟩
  have hcpf := cpf_union Q F u hk
  have hV := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
  let y := pieceT Q (some F) u 1 x
  have hy : y ∈ underlying Q σ := partner_mem Q F u hk hx
  have hyy := partner_mem Q F u hk hy
  have h2 := untwisted_twice Q F u hV
  change pieceT Q (some F) u 1 y = _ at h2
  have hroot := congrArg CPFVtx.root h2
  change (pieceT Q (some F) u 1 y).root = x.root at hroot
  have hxx := F16.cpf_root_injOn Q.cs Q.chi _ hcpf _ hyy x hx hroot
  have hvv : grp Q u (grp Q u x.pt) = x.pt := congrArg CPFVtx.pt (h2.symm.trans hxx)
  have hfix : grp Q u x.pt = x.pt := by
    have hd : pLin Q u 1 (grp Q u x.pt - x.pt) = (-1 : ℝ) • (grp Q u x.pt - x.pt) := by
      change grp Q u (Finsupp.mapDomain id _) = _
      rw [Finsupp.mapDomain_id,map_sub,hvv,neg_one_smul,neg_sub]
    exact sub_eq_zero.mp (hm _ hd)
  have hpt := (B_partner Q F u x hV (nfree_excludes_N_label Q F u L b hs hx)).1
  change y.pt = -grp Q u x.pt at hpt
  rw [hfix, sheet_at Q hsh hy, sheet_at Q hsh hx, ← map_neg] at hpt
  have hxv : xv Q.chi y.root = -xv Q.chi x.root := by
    have hh := congrArg (grp Q (g*b)⁻¹) hpt
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using hh
  have hroot : y.root = -x.root := by
    rw [← F44.Bridge.xv_sub Q.cs Q.chi y.root,hxv,map_neg,neg_sub_neg]
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg (F44.Bridge.xv_sub Q.cs Q.chi x.root))
  apply no_antipodes Q (labels_face Q hcpf) (Finset.mem_image_of_mem _ hx)
  rw [← hroot]
  exact Finset.mem_image_of_mem _ hy

theorem empty_in_block : ∅ ∈ Ublk Q F u 1 L b := by
  classical
  refine Finset.mem_filter.mpr ⟨(piece_complex Q F u 1).1,1,(parabolic Q.cs ↑L).one_mem,?_⟩
  simp [InSheet]

theorem nfree_block_of_fixMinus (hm : FixTriv Q u 1 (-1)) (hA : Ablk Q F u 1 L b = ∅) :
    Ublk Q F u 1 L b = {∅} := by
  classical
  have hM := (nfree_pairs Q F u L (fun _ => 0) b hA).1
  ext σ
  rw [Finset.mem_singleton]
  constructor
  · intro hs
    exact M_empty_faces_of_fixMinus Q F u L b hm (by rwa [hM])
  · rintro rfl
    exact empty_in_block Q F u L b

theorem adjoin_negative (hnf : IsNF Q L u 1) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Ublk Q F u 1 L b) : Ablk Q F u 1 L b ∪ σ ∈ Ublk Q F u 1 L b := by
  classical
  let A := Ablk Q F u 1 L b
  let X := underlying Q A
  let Y := underlying Q σ
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  have han := negative_face Q F u L b hnf
  have hsn := negative_sheet Q F u L b hnf hg
  have hX := (F44.Bridge.mem_gammaC_iff Q.chi _).mp (labels_face Q (cpf_union Q F u han))
  have hY := (F44.Bridge.mem_gammaC_iff Q.chi _).mp (labels_face Q (cpf_union Q F u hk))
  let f := (X.image CPFVtx.root) ∪ Y.image CPFVtx.root
  have hcross {a b' : Q.B →₀ ℝ} (ha : a ∈ X.image CPFVtx.root) (hb : b' ∈ Y.image CPFVtx.root)
      (hne : a ≠ b') : Compat Q.chi a b' := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact negative_compatible Q F u L b hnf hσ hx hy hne
  have hf : f ∈ gammaC Q.chi := by
    apply (F44.Bridge.mem_gammaC_iff Q.chi _).mpr
    refine ⟨Finset.union_subset hX.1 hY.1, ?_⟩
    intro a ha a' ha' hne
    rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp ha' with h' | h'
    · exact hX.2 _ h _ h' hne
    · exact hcross h h' hne
    · exact ((F44.Bridge.compat_symm Q.cs Q.irr Q.chi (hY.1 h) (hX.1 h') hne).2 (hcross h' h hne.symm))
    · exact hY.2 _ h _ h' hne
  have hsall : InSheet Q (g*b) (A ∪ σ) := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hsn a) (hs a)
  refine Finset.mem_filter.mpr ⟨?_,g,hg,hsall⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp han).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1)),?_⟩
  apply (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mpr
  refine ⟨f,hf,g*b,?_⟩
  have he : (underlying Q (A ∪ σ)).image CPFVtx.root = f := by
    change ((A ∪ σ).biUnion AtomOf.val).image CPFVtx.root =
      (A.biUnion AtomOf.val).image CPFVtx.root ∪ (σ.biUnion AtomOf.val).image CPFVtx.root
    have hh : (A ∪ σ).biUnion AtomOf.val = A.biUnion AtomOf.val ∪ σ.biUnion AtomOf.val := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_biUnion,Finset.mem_union]
      constructor
      · rintro ⟨a,ha | ha,hx⟩
        · exact Or.inl ⟨a,ha,hx⟩
        · exact Or.inr ⟨a,ha,hx⟩
      · rintro (⟨a,ha,hx⟩ | ⟨a,ha,hx⟩)
        · exact ⟨a,Or.inl ha,hx⟩
        · exact ⟨a,Or.inr ha,hx⟩
    rw [hh,Finset.image_union]
  intro x
  constructor
  · intro hx
    refine ⟨x.root, he ▸ Finset.mem_image_of_mem _ hx, ?_⟩
    cases x with
    | mk r y => exact congrArg (CPFVtx.mk r) (sheet_at Q hsall hx).symm
  · rintro ⟨r,hr,rfl⟩
    rw [← he] at hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    cases y with
    | mk r y =>
      have hh := sheet_at Q hsall hy
      change y = grp Q (g*b) (xv Q.chi r) at hh
      change (⟨r,grp Q (g*b) (xv Q.chi r)⟩ : CPFVtx Q.B) ∈ _
      rwa [← hh]

/-- A sheet contains the whole negative simplex precisely when its displacement
from the base sheet stabilizes the canonical negative vertices. -/
theorem negative_sheet_stab (hnf : IsNF Q L u 1) (h : Q.G) :
    InSheet Q (b*h) (Ablk Q F u 1 L b) ↔
      h ∈ stabF Q.cs ((negativeTypes Q F u L b).image (standardNegative Q)) := by
  classical
  have hb := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  rw [in_stab_negative]
  constructor
  · intro hh i hi
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
    have he := (hh a ha x hx).symm.trans (hb a ha x hx)
    rw [hr] at he
    change vec Q (b*h) _ = vec Q b _ at he
    rw [vec_mul] at he
    exact F16.Glue.geometricRepresentation_apply_injective Q.cs b he
  · intro hh a ha x hx
    obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hi := (mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩
    rw [hb a ha x hx,hr]
    change vec Q b _ = vec Q (b*h) _
    rw [vec_mul,show vec Q h (xv Q.chi (-simpleRoot i)) = _ from hh i hi]

theorem link_eq_M (hnf : IsNF Q L u 1) :
    link (Ublk Q F u 1 L b) (Ablk Q F u 1 L b) = Mblk Q F u 1 L b := by
  classical
  apply Finset.Subset.antisymm (link_in_M Q F u L b)
  intro σ hs
  have hu := (Finset.mem_filter.mp hs).1
  exact Finset.mem_filter.mpr ⟨hu,disjoint_A_of_M Q F u L b hs,
    by simpa only [Finset.union_comm] using adjoin_negative Q F u L b hnf hu⟩

theorem M_in_ambient_link (hnf : IsNF Q L u 1) {σ} (hs : σ ∈ Mblk Q F u 1 L b) :
    σ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b) := by
  classical
  obtain ⟨hu,hd,ha⟩ := Finset.mem_filter.mp (show σ ∈ link (Ublk Q F u 1 L b) (Ablk Q F u 1 L b) by
    rwa [link_eq_M Q F u L b hnf])
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,hd,(Finset.mem_filter.mp ha).1⟩

abbrev restrictFaces {V : Type} [LinearOrder V] (S : Finset V) (D : Finset (Finset V)) :=
  D.image (fun s => s.subtype (· ∈ S))

theorem mem_restrictFaces {V : Type} [LinearOrder V] {S : Finset V} {D : Finset (Finset V)}
    (hS : ∀ s ∈ D, s ⊆ S) (s : Finset S) :
    s ∈ restrictFaces S D ↔ s.map (Function.Embedding.subtype (· ∈ S)) ∈ D := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    rwa [F11.Iso.map_subtype_of_subset (hS _ ht)]
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,F11.Iso.subtype_map_sub s⟩

theorem push_restrictFaces {V : Type} [LinearOrder V] {S : Finset V} {D : Finset (Finset V)}
    (hS : ∀ s ∈ D, s ⊆ S) :
    F10.push (OrderEmbedding.subtype (fun v => v ∈ S)) (restrictFaces S D) = D := by
  ext t
  rw [F10.Stellar.mem_push_iff]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact (mem_restrictFaces hS s).mp hs
  · intro ht
    exact ⟨_,Finset.mem_image_of_mem _ ht,F11.Iso.map_subtype_of_subset (hS t ht)⟩

/-- A relabelling of the new faces in the vertex sets of two ambient complexes
induces the relative homology equivalence, including when the old part is void. -/
theorem relative_homIso {V W : Type} [LinearOrder V] [LinearOrder W]
    {S : Finset V} {T : Finset W} {U O : Finset (Finset V)} {P D : Finset (Finset W)}
    (e : S ≃ T) (hS : ∀ s ∈ U, s ⊆ S) (hT : ∀ s ∈ P, s ⊆ T)
    (h : ∀ s : Finset S, s.map (Function.Embedding.subtype (· ∈ S)) ∈ U \ O ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ T)) ∈ P \ D)
    (i : ℤ) : Nonempty (relHomology U O i ≃ₗ[ℤ] relHomology P D i) := by
  classical
  have hs : ∀ s ∈ U \ O, s ⊆ S := fun s h => hS s (Finset.mem_sdiff.mp h).1
  have ht : ∀ s ∈ P \ D, s ⊆ T := fun s h => hT s (Finset.mem_sdiff.mp h).1
  have he : F4.relabel e (restrictFaces S (U \ O)) = restrictFaces T (P \ D) := by
    apply F4.RelPreds.relabel_ext e
    intro s
    rw [F4.RelPreds.mem_relabel_map,mem_restrictFaces hs,mem_restrictFaces ht]
    exact h s
  have a := F11.Iso.homIso_push (OrderEmbedding.subtype (fun x => x ∈ S)) (restrictFaces S (U \ O))
  have b := F11.Iso.homIso_push (OrderEmbedding.subtype (fun y => y ∈ T)) (restrictFaces T (P \ D))
  rw [push_restrictFaces hs] at a
  rw [push_restrictFaces ht] at b
  have c := F11.Iso.homIso_relabel e (restrictFaces S (U \ O))
  rw [he] at c
  exact (F11.Iso.homIso_trans' a (F11.Iso.homIso_trans' c (F11.Iso.homIso_symm' b))).2 i

def Acyclic {V : Type} [LinearOrder V] (X : Finset (Finset V)) : Prop :=
  ∀ n : ℤ, Subsingleton (homology X n)

theorem rel_vanish_acyclic {V : Type} [LinearOrder V] {X C : Finset (Finset V)}
    (hX : IsComplex X) (hC : IsComplex C) (hCX : C ⊆ X) (hc : Acyclic C) (n : ℤ) :
    Subsingleton (homology X n) ↔ Subsingleton (relHomology X C n) := by
  haveI := hc n
  haveI := hc (n-1)
  rw [F6.vanish_iff_conn C X hC hX hCX n]
  constructor
  · intro h
    exact h.2.subsingleton
  · intro h
    exact ⟨fun x => ⟨0,Subsingleton.elim _ _⟩,fun x y _ => h.elim x y⟩

abbrev coneFaces {V : Type} [LinearOrder V] [Fintype V] (p : V) (O : Finset (Finset V)) :=
  Finset.univ.filter (fun s : Finset V => s.erase p ∈ O)

theorem cone_mem {V : Type} [LinearOrder V] [Fintype V] {p : V} {O : Finset (Finset V)} {s} :
    s ∈ coneFaces p O ↔ s.erase p ∈ O := by simp [coneFaces]

theorem cone_complex {V : Type} [LinearOrder V] [Fintype V] {p : V} {O : Finset (Finset V)}
    (ho : IsComplex O) : IsComplex (coneFaces p O) := by
  refine ⟨cone_mem.mpr (by simpa using ho.1),?_⟩
  intro s hs t ht
  exact cone_mem.mpr (ho.2 _ (cone_mem.mp hs) _ (Finset.erase_subset_erase _ ht))

theorem cone_acyclic {V : Type} [LinearOrder V] [Fintype V] (p : V) (O : Finset (Finset V))
    (ho : IsComplex O) (hf : ∀ s ∈ O, p ∉ s) : Acyclic (coneFaces p O) := by
  classical
  let C := coneFaces p O
  let edge (s : Finset V) := (s,insert p s)
  let M := O.image edge
  have hm : F2.IsMatching C M := by
    constructor
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
      have hp := hf s hs
      refine ⟨cone_mem.mpr (by simpa [edge, Finset.erase_eq_of_notMem hp] using hs),
        cone_mem.mpr (by simpa [edge, Finset.erase_insert hp] using hs),Finset.subset_insert _ _,?_⟩
      exact Finset.card_insert_of_notMem hp
    · intro x hx
      let s := x.erase p
      have he : M.filter (fun e => e.1 = x ∨ e.2 = x) ⊆ {edge s} := by
        intro e he
        obtain ⟨hem,hx'⟩ := Finset.mem_filter.mp he
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hem
        apply Finset.mem_singleton.mpr
        apply congrArg edge
        change y = x ∨ insert p y = x at hx'
        rcases hx' with rfl | rfl
        · exact (Finset.erase_eq_of_notMem (hf _ hy)).symm
        · exact (Finset.erase_insert (hf _ hy)).symm
      exact (Finset.card_le_card he).trans_eq (Finset.card_singleton _)
  let rank (s : Finset V) : ℤ := (if p ∈ s then Fintype.card V + 2 else 0 : ℤ) - s.card
  have inc {s t} (h : F2.HasseEdge C M s t) : rank s < rank t := by
    obtain ⟨hs,ht,hm | hd⟩ := h
    · obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hm.2
      have h₁ : r = s := congrArg Prod.fst he
      have h₂ : insert p r = t := congrArg Prod.snd he
      subst s
      subst t
      simp only [rank,if_neg (hf r hr),Finset.mem_insert_self,if_true,Finset.card_insert_of_notMem (hf r hr),
        Nat.cast_add,Nat.cast_one]
      omega
    · obtain ⟨⟨hsub,hcard⟩,hne⟩ := hd
      have hp : p ∈ s ↔ p ∈ t := by
        refine ⟨fun hps => ?_,fun hpt => hsub hpt⟩
        by_contra hpt
        have hsub' : t ⊆ s.erase p := fun j hj => Finset.mem_erase.mpr ⟨fun e => hpt (e ▸ hj),hsub hj⟩
        have he : t = s.erase p := Finset.eq_of_subset_of_card_le hsub' (by rw [Finset.card_erase_of_mem hps]; omega)
        apply hne
        exact Finset.mem_image.mpr ⟨s.erase p,cone_mem.mp hs,by simp [edge,he,Finset.insert_erase hps]⟩
      unfold rank
      by_cases hh : p ∈ s
      · simp only [if_pos hh,if_pos (hp.mp hh)]; omega
      · simp only [if_neg hh,if_neg (mt hp.mpr hh)]; omega
  have hacy : F2.IsAcyclic C M := by
    intro x h
    have hpath {s t} (hp : Relation.TransGen (F2.HasseEdge C M) s t) : rank s < rank t := by
      induction hp with
      | single e => exact inc e
      | tail _ e ih => exact ih.trans (inc e)
    exact (lt_irrefl _) (hpath h)
  intro n
  apply (F2.morse_homology C (cone_complex ho) M hm hacy (n+1) ?_).1 n (by omega)
  intro s hs
  obtain ⟨hC,hn⟩ := Finset.mem_filter.mp hs
  have hpair := hn (edge (s.erase p)) (Finset.mem_image_of_mem _ (cone_mem.mp hC))
  by_cases hp : p ∈ s
  · exact (hpair.2 (Finset.insert_erase hp)).elim
  · exact (hpair.1 (Finset.erase_eq_of_notMem hp)).elim

/-- Trivial fixed space in normal form forces the full left parabolic. -/
theorem full_parabolic_of_fixPlus (hnf : IsNF Q L u 1) (he : FixTriv Q u 1 1) :
    L = Finset.univ := by
  classical
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  have hgen : ∀ j ∈ L, grp Q (Q.cs.simple j) (ω i) = ω i := by
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,hω i j,if_neg hji]
    simp
  have hd : dlin Q (1 : Equiv.Perm Q.B) (ω i) = ω i := by
    change Finsupp.mapDomain id _ = _
    rw [Finsupp.mapDomain_id]
  have hzero := he (ω i) (by simpa only [one_smul] using (hnf.2.2 _).2 ⟨hgen,hd⟩)
  have hh := hω i i
  rw [hzero] at hh
  simpa using hh

/-- At full left parabolic the unique block is the entire piece, with void old part. -/
theorem single_block (hfull : L = Finset.univ) (ho : IsBlockOrder Q L tb) :
    Ublk Q F u 1 L b = piece Q (some F) u 1 ∧ Oblk Q F u 1 L tb b = ∅ := by
  classical
  subst L
  have hP : parabolic Q.cs (↑(Finset.univ : Finset Q.B)) = ⊤ := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
  constructor
  · ext σ
    constructor
    · exact fun hs => (Finset.mem_filter.mp hs).1
    · intro hs
      obtain ⟨f,hf,w,hw⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mp (cpf_union Q F u hs)
      refine Finset.mem_filter.mpr ⟨hs,w*b⁻¹,?_,?_⟩
      · rw [hP]; trivial
      · rw [mul_assoc,inv_mul_cancel,mul_one]
        intro a ha x hx
        obtain ⟨r,hr,heq⟩ := (hw x).mp (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
        rw [← heq]
        rfl
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro σ hs
    obtain ⟨_,b',hlt,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).2
    have he : tb b = tb b' := (ho.1 _ _).mpr (by rw [hP]; trivial)
    omega

theorem fixed_conj (g w : Q.G) (x : Q.B →₀ ℝ) :
    vec Q (w⁻¹*g*w) x = x ↔ vec Q g (vec Q w x) = vec Q w x := by
  rw [mul_assoc,vec_mul,vec_mul]
  constructor
  · intro h
    calc
      vec Q g (vec Q w x) = vec Q w (vec Q w⁻¹ (vec Q g (vec Q w x))) :=
        (F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w _).symm
      _ = vec Q w x := congrArg (vec Q w) h
  · intro h
    rw [h,vec_inv]

/-- A component is put in normal form by moving its transverse vector into
the closed dominant chamber. The same parabolic is the stabilizer used to
index its blocks. -/
theorem normalize_at_vector (v : Q.G) (q : Q.B →₀ ℝ) (hv : vec Q v q = q)
    (hfix : ∀ x, vec Q v x = x → ∀ g : Q.G, vec Q g q = q → vec Q g x = x) :
    ∃ w : Q.G, ∃ S : Finset Q.B,
      IsNF Q S (w*v*w⁻¹) 1 ∧
      (∀ g : Q.G, g ∈ parabolic Q.cs ↑S ↔ vec Q (w⁻¹*g*w) q = q) := by
  classical
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs q
  let S := (F9.wallIndices Q.M (vec Q w q)).toFinset
  have hstab (g : Q.G) : g ∈ parabolic Q.cs ↑S ↔ vec Q g (vec Q w q) = vec Q w q := by
    have h := F9.Glue.fix_iff_mem_parabolic Q.cs hw g
    change g ∈ F9.parabolic Q.cs (↑S) ↔ _
    rw [show (↑S : Set Q.B) = F9.wallIndices Q.M (vec Q w q) by simp [S]]
    exact h.symm
  have hv' : w*v*w⁻¹ ∈ parabolic Q.cs ↑S := by
    apply (hstab _).2
    rw [mul_assoc,vec_mul,vec_mul,vec_inv,hv]
  refine ⟨w,S,⟨fun _ => Iff.rfl,hv',?_⟩,fun g => (hstab g).trans (fixed_conj Q g w q).symm⟩
  intro x
  have hd : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  change vec Q (w*v*w⁻¹) (dlin Q 1 x) = x ↔ _
  rw [hd]
  constructor
  · intro h
    refine ⟨?_,rfl⟩
    have hx : vec Q v (vec Q w⁻¹ x) = vec Q w⁻¹ x :=
      (fixed_conj Q v w⁻¹ x).1 (by simpa only [inv_inv] using h)
    intro i hi
    let g := Q.cs.simple i
    have hg : g ∈ parabolic Q.cs ↑S :=
      Subgroup.subset_closure ⟨i,hi,rfl⟩
    have hh := hfix _ hx (w⁻¹*g*w) ((fixed_conj Q g w q).2 ((hstab g).1 hg))
    have hwx : vec Q w (vec Q w⁻¹ x) = x :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
    simpa only [hwx] using (fixed_conj Q g w (vec Q w⁻¹ x)).1 hh
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q S hs hv'

theorem eq_of_pairings (x y : Q.B →₀ ℝ) (h : ∀ a, form Q a x = form Q a y) : x = y := by
  by_contra hn
  have hp := F8.geometricForm_pos Q.cs (x-y) (sub_ne_zero.mpr hn)
  change 0 < form Q (x-y) (x-y) at hp
  rw [map_sub,h (x-y),sub_self] at hp
  exact (lt_irrefl _ hp)

/-- Represent restriction of the ambient transverse functional by a vector
in the geometric representation of the component. -/
theorem restricted_vector (C : CoxFactor) (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (E : Q.B →₀ ℝ) :
    ∃ q : C.B →₀ ℝ, ∀ a, form C a q = form Q (j a) E := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights C.cs
  let q := ∑ i, form Q (j (simpleRoot i)) E • ω i
  have hq (k : C.B) : form C (simpleRoot k) q = form Q (j (simpleRoot k)) E := by
    dsimp only [q]
    rw [map_sum]
    simp [form,hw,smul_eq_mul]
  refine ⟨q,fun a => ?_⟩
  change F8.CoxeterMatrix.geometricForm C.M a q = _
  rw [F8.CH.form_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single a]
  unfold Finsupp.sum
  rw [map_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) E
  rw [hq,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

/-- If the simple reflections move vectors only inside the component
subspace, then so does its entire embedded group. -/
theorem displacement (C : CoxFactor) (ι : C.G →* Q.G) (D : Submodule ℝ (Q.B →₀ ℝ))
    (h : ∀ i E, vec Q (ι (C.cs.simple i)) E - E ∈ D) (g : C.G) :
    ∀ E, vec Q (ι g) E - E ∈ D := by
  have hg : g ∈ Subgroup.closure (Set.range C.cs.simple) := by
    rw [C.cs.subgroup_closure_range_simple]; trivial
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact h i
  | one => intro E; simp [vec,grp]
  | mul a b _ _ ha hb =>
    intro E
    rw [map_mul,vec_mul]
    convert D.add_mem (ha (vec Q (ι b) E)) (hb E) using 1 <;> abel
  | inv a _ ha =>
    intro E
    rw [map_inv]
    have he := D.neg_mem (ha (vec Q (ι a)⁻¹ E))
    have hinv : vec Q (ι a) (vec Q (ι a)⁻¹ E) = E :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs _ _
    simpa only [hinv,neg_sub] using he

theorem form_label (a : Q.B →₀ ℝ) (i : Q.B) :
    form Q (simpleRoot i) (lam Q a) = if Q.chi.colour i then a i / 2 else -(a i / 2) := by
  have H := F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) (simpleRoot i) (xv Q.chi a)
  change form Q (vec Q (cw Q) (simpleRoot i)) (xv Q.chi a) = form Q (simpleRoot i) (lam Q a) at H
  rw [← H]
  cases hi : Q.chi.colour i with
  | true => exact (F44.form_xv Q.cs Q.chi a).2 i hi
  | false =>
    have hw : vec Q (cw Q) (simpleRoot i) = -simpleRoot i := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (simpleRoot i) = _
      rw [F44.Bridge.prod_apply,Finset.sum_eq_single i]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji
          ((Finset.mem_filter.mp hj).2.trans hi.symm)]
        simp
      · simp [hi]
    rw [hw]
    change F16.CoxeterMatrix.geometricForm Q.M (-simpleRoot i) (xv Q.chi a) = -(a i / 2)
    rw [map_neg,LinearMap.neg_apply,(F44.form_xv Q.cs Q.chi a).1 i hi]

/-- Existence of the restricted Coxeter system with inherited colours and an
injective inclusion onto the type-complement parabolic. -/
theorem restrict_types (I : Finset Q.B) :
    let C := Finset.univ \ I
    ∃ (G : Type) (_ : Group G) (M : CoxeterMatrix C) (cs : CoxeterSystem M G)
      (χ : Bicolouring cs) (ι : G →* Q.G),
      (∀ i j, M i j = Q.M i.val j.val) ∧ (∀ i, χ.colour i = Q.chi.colour i.val) ∧
      (∀ i, ι (cs.simple i) = Q.cs.simple i.val) ∧ Function.Injective ι ∧
      ι.range = parabolic Q.cs (↑I)ᶜ := by
  classical
  let C : Finset Q.B := Finset.univ \ I
  obtain ⟨G,inst,M,cs,ι,hM,hs,hinj⟩ := F53.EmbApi.restrict_embed Q.cs C
  let χ : Bicolouring cs :=
    { colour := fun i => Q.chi.colour i.val
      comm := fun i j h => by
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        apply hinj
        rw [map_mul,map_mul,hs,hs]
        exact (Q.chi.comm i.val j.val h).eq }
  refine ⟨G,inst,M,cs,χ,ι,hM,fun _ => rfl,hs,hinj,?_⟩
  have he : ι '' Set.range cs.simple = Q.cs.simple '' (↑I : Set Q.B)ᶜ := by
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val,(Finset.mem_sdiff.mp i.property).2,(hs i).symm⟩
    · rintro ⟨j,hj,rfl⟩
      let i : C := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact ⟨_,⟨i,rfl⟩,hs i⟩
  change ι.range = Subgroup.closure _
  rw [← he,← MonoidHom.map_closure,cs.subgroup_closure_range_simple,MonoidHom.range_eq_map]

/-- Split an arbitrary restricted Coxeter system into irreducible factors,
with the standard embedding on each factor and an explicit CPF join map. -/
theorem component_presentation {B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G]
    {D : CoxeterMatrix B} (cs : CoxeterSystem D G) (χ : Bicolouring cs) :
    ∃ P : ParaPres B G,
      F49.ProdApiAuxBlock.PD cs χ P ∧ Function.Bijective (pelt P) ∧
      rankP P = Fintype.card B ∧
      let f : PVtx P → CPFVtx B := fun x =>
        ⟨Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.root,
         Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.pt⟩
      Set.BijOn f ↑(verts (cpfP P)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP P), t ∈ cpfP P ↔ t.image f ∈ cpf cs χ) ∧
      (∀ g, ∀ x ∈ verts (cpfP P), f (pact P g x) = act cs (pelt P g) (f x)) := by
  classical
  have hh : stabF cs (∅ : Finset (CPFVtx B)) =
      (parabolic cs (↑(Finset.univ : Finset B))).map (MulAut.conj (1 : G)).toMonoidHom := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
    ext g
    constructor
    · intro _
      exact ⟨g,Subgroup.mem_top _,by simp⟩
    · intro _
      change Finset.image (act cs g) ∅ = ∅
      exact Finset.image_empty _
  obtain ⟨R,hR,hr⟩ := F53.PresApi.pres_core cs χ ∅ 1 Finset.univ hh
  obtain ⟨hg,hm,hc,hin,hcross,hι,_⟩ := hR
  let P : ParaPres B G :=
    { R with
      y := 1
      iota := fun j => (MulAut.conj R.y⁻¹).toMonoidHom.comp (R.iota j) }
  have hg' (j) (i : (P.Q j).B) : P.iota j ((P.Q j).cs.simple i) = cs.simple (P.e j i) := by
    change R.y⁻¹ * R.iota j ((R.Q j).cs.simple i) * (R.y⁻¹)⁻¹ = cs.simple (R.e j i)
    rw [hg]; group
  have hr' : rankP P = Fintype.card B := by simpa only [P,rankP,Finset.card_univ] using hr
  let f := fun p : Σ j, (P.Q j).B => P.e p.1 p.2
  have all : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (show Function.Injective f from hin),Finset.card_univ,
      Finset.card_univ,Fintype.card_sigma]
    exact hr'.ge
  have hsur (i : B) : ∃ p, f p = i := by
    have h : i ∈ Finset.univ.image f := all ▸ Finset.mem_univ _
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    exact ⟨p,hp⟩
  have hcov (i : B) : ∃ j k, P.e j k = i := by
    obtain ⟨⟨j,k⟩,hh⟩ := hsur i
    exact ⟨j,k,hh⟩
  have hp : IsParaPres cs χ ∅ P := by
    refine ⟨?_,hm,hc,hin,hcross,?_,?_⟩
    · intro j i
      change P.iota j _ = (1 : G) * _ * 1⁻¹
      simpa only [one_mul,inv_one,mul_one] using hg' j i
    · intro j
      exact (MulAut.conj R.y⁻¹).injective.comp (hι j)
    · have heq : (⋃ j, Set.range (P.e j)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro i
        obtain ⟨j,k,hk⟩ := hcov i
        exact Set.mem_iUnion.mpr ⟨j,k,hk⟩
      rw [heq]
      simpa only [Finset.coe_univ] using hh
  have hsurG (g : G) : ∃ t, pelt P t = g := by
    change g ∈ Set.range (pelt P)
    rw [F53.Shared.range_pelt cs χ ∅ P hp]
    change Finset.image (act cs g) ∅ = ∅
    exact Finset.image_empty _
  exact ⟨P,⟨hg',hm,hc,hin,hcross,hcov⟩,⟨F53.Shared.pelt_injective cs χ ∅ P hp,hsurG⟩,hr',
    F49.prod_cpf cs χ P hg' hm hc hin hcross hcov⟩

def jColour (F : F16.Refl) : Bool := match F with | .S => false | .SR => true

def negLabel (a : Q.B →₀ ℝ) : Prop := ∃ i, InJ Q F i ∧ a = -simpleRoot i

open Classical in
/-- Point and root formulas for an untwisted reflection at an arbitrary CPF
vertex, including the exceptional negative simple labels. -/
theorem vertex_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    let T := pieceT Q (some F) u 1
    (T x).root = (if negLabel Q F x.root then x.root else vec Q (Q.chi.prod (!(jColour F))) x.root) ∧
    (T x).pt = (if negLabel Q F x.root then vec Q u x.pt else -(vec Q u x.pt)) := by
  classical
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have hd : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  by_cases hn : negLabel Q F x.root
  · obtain ⟨i,hi,hr⟩ := hn
    have hp : negLabel Q F x.root := ⟨i,hi,hr⟩
    simp only [if_pos hp]
    refine ⟨fixed_N_label Q F u i hi x hr,?_⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).pt = _
    rw [hd]
    cases F with
    | S => rw [Fx,F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨i,hi,hr⟩]; rfl
    | SR => rw [Fx,(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hi,hr⟩]; rfl
  · simp only [if_neg hn]
    refine ⟨?_,(B_partner Q F u x hx hn).1⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).root = _
    rw [hd]
    cases F with
    | S =>
      change Sphi Q.chi x.root = _
      have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
        rintro ⟨i,hi,he⟩
        exact hn ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi,he⟩
      rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi,F32.tauC,if_neg hτ] <;> rfl
    | SR => exact F44.Vert.srphi_other Q.cs Q.chi ha hn

theorem negLabel_embed (C : CoxFactor) (e : C.B → Q.B) (he : Function.Injective e)
    (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i)) (a : C.B →₀ ℝ) :
    negLabel Q F (Finsupp.mapDomain e a) ↔ negLabel C F a := by
  classical
  constructor
  · rintro ⟨i,hi,ha⟩
    have hre : ∃ k, e k = i := by
      by_contra hn
      have hh := congrArg (fun x : Q.B →₀ ℝ => x i) ha
      have hz : (Finsupp.mapDomain e a) i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hn
      simp [hz,simpleRoot] at hh
    obtain ⟨k,rfl⟩ := hre
    refine ⟨k,?_,Finsupp.mapDomain_injective he ?_⟩
    · simpa [InJ,hc] using hi
    · change Finsupp.mapDomain e a = Finsupp.lmapDomain ℝ ℝ e (-simpleRoot k)
      rw [map_neg]; exact ha.trans (congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e k))
  · rintro ⟨k,hk,rfl⟩
    refine ⟨e k,by simpa [InJ,hc] using hk,?_⟩
    change Finsupp.lmapDomain ℝ ℝ e (-simpleRoot k) = -simpleRoot (e k)
    rw [map_neg]; exact congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e k).symm

theorem negative_colour {i : Q.B} (hi : i ∈ negativeTypes Q F u L b) :
    Q.chi.colour i = jColour F := by
  classical
  obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
  obtain ⟨j,hj,he⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
  exact (neg_simple_inj Q (he.symm.trans hr)) ▸ hj

theorem canonical_negative {g : Q.G} (hs : InSheet Q g (Ablk Q F u 1 L b)) :
    underlying Q (Ablk Q F u 1 L b) = ((negativeTypes Q F u L b).image (standardNegative Q)).image (act Q.cs g) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,hi,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hm := (mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem (standardNegative Q) hm,?_⟩
    have hpt := hs a ha x hx
    rw [hr] at hpt
    cases x
    exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
    have hpt := hs a ha x hx
    rw [hr] at hpt
    have he : act Q.cs g (standardNegative Q i) = x := by
      cases x
      exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
    rw [he]
    exact Finset.mem_biUnion.mpr ⟨a,ha,hx⟩

/-- On a translated sheet the canonical parabolic CPF map preserves labels
and sends each sheet of the stabilizer to the corresponding parabolic sheet. -/
theorem parabolic_link_sheets {B' G : Type} [Fintype B'] [Group G] [Finite G] {D : CoxeterMatrix B'}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (e : B' → Q.B) (he : Function.Injective e)
    (hrange : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ j, e j = i) (hM : ∀ i j, D i j = Q.M (e i) (e j))
    (hc : ∀ i, χ.colour i = Q.chi.colour (e i)) (ι : G →* Q.G) (hι : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))
    (g : Q.G) (hs : InSheet Q g (Ablk Q F u 1 L b)) :
    let I := negativeTypes Q F u L b
    let z := if jColour F then (1 : Q.G) else (I.toList.map Q.cs.simple).prod
    let φ := fun v => F58.psiJ0 Q.cs e I (jColour F) (act Q.cs g⁻¹ v)
    let X := link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b))
    Set.BijOn φ (↑(verts X)) (↑(verts (cpf cs χ))) ∧
    (∀ s ⊆ verts X, s ∈ X ↔ s.image φ ∈ cpf cs χ) ∧
    (∀ v ∈ verts X, Finsupp.mapDomain e (φ v).root = v.root) ∧
    ∀ q : G, ∀ a ∈ aPos cs, φ ⟨Finsupp.mapDomain e a,
        grp Q (g*(z*ι q*z⁻¹)) (xv Q.chi (Finsupp.mapDomain e a))⟩ =
      ⟨a,F16.CoxeterSystem.geometricRepresentation cs q (xv χ a)⟩ := by
  have hcol := fun i hi => negative_colour Q F u L b (i := i) hi
  have h := F58.psi_translate Q.cs Q.chi _ _ hcol cs χ e he hrange hM hc g
  have h' := (F58.psi_equiv Q.cs Q.chi _ _ hcol cs χ e he hrange hM hc ι hι).1
  rw [canonical_negative Q F u L b hs]
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro q a ha
  let v := Finsupp.mapDomain e a
  let I := negativeTypes Q F u L b
  let z : Q.G := if jColour F then 1 else (I.toList.map Q.cs.simple).prod
  have hcancel : act Q.cs g⁻¹ (⟨v, grp Q (g*(z*ι q*z⁻¹)) (xv Q.chi v)⟩ : CPFVtx Q.B) =
      ⟨v, grp Q (z*ι q*z⁻¹) (xv Q.chi v)⟩ := by
    change CPFVtx.mk v (vec Q g⁻¹ (vec Q (g*(z*ι q*z⁻¹)) _)) = _
    rw [vec_mul,vec_inv]
  dsimp only
  rw [hcancel]
  exact h' q a ha

theorem untwisted_T (x : CPFVtx Q.B) :
    pieceT Q (some F) u 1 x = Fx Q.chi F (act Q.cs u x) := by
  have he : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change Fx Q.chi F (act Q.cs u _) = _
  rw [he]

theorem untwisted_maps_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (pieceT Q (some F) u 1) ∈ cpf Q.cs Q.chi := by
  have he : pieceT Q (some F) u 1 = Fx Q.chi F ∘ act Q.cs u := funext (untwisted_T Q F u)
  rw [he, ← Finset.image_image]
  exact (F18.isSimpAut_faces _ _ (F16.cpf_isComplex Q.cs Q.chi) (F44.jvtgt Q F).1).1 _ (F16.act_mem_cpf Q.cs Q.chi _ hs u)

theorem untwisted_injOn : Set.InjOn (pieceT Q (some F) u 1) (↑(verts (cpf Q.cs Q.chi))) := by
  intro x hx y hy he
  rw [untwisted_T,untwisted_T] at he
  have hxy := (F44.jvtgt Q F).1.1.injOn (F44.Vert.act_mem_verts Q.cs Q.chi _ hx)
    (F44.Vert.act_mem_verts Q.cs Q.chi _ hy) he
  have hr := congrArg CPFVtx.root hxy
  change x.root = y.root at hr
  have hp := F16.Glue.geometricRepresentation_apply_injective Q.cs u (congrArg CPFVtx.pt hxy)
  cases x; cases y
  exact congrArg₂ CPFVtx.mk hr hp

theorem link_complex {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : IsComplex X) {t : Finset V} (ht : t ∈ X) : IsComplex (link X t) := by
  classical
  constructor
  · exact Finset.mem_filter.mpr ⟨hX.1, by simp, by simpa using ht⟩
  · intro s hs r hrs
    obtain ⟨hs,hd,hu⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hX.2 _ hs _ hrs,hd.mono_left hrs,
      hX.2 _ hu _ (Finset.union_subset_union hrs (Finset.Subset.refl _))⟩

theorem negative_link_maps (hnf : IsNF Q L u 1) :
    let t := underlying Q (Ablk Q F u 1 L b)
    Set.MapsTo (pieceT Q (some F) u 1) (↑(verts (link (cpf Q.cs Q.chi) t))) (↑(verts (link (cpf Q.cs Q.chi) t))) := by
  classical
  dsimp only
  let t := underlying Q (Ablk Q F u 1 L b)
  let T := pieceT Q (some F) u 1
  have ha := negative_face Q F u L b hnf
  have ht : t ∈ cpf Q.cs Q.chi := cpf_union Q F u ha
  have he : t.image T = t := by
    have him := Finset.mem_image_of_mem (fun a => a.biUnion AtomOf.val) ha
    unfold piece at him
    rw [(F16.orbitC_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)).1] at him
    exact (Finset.mem_filter.mp him).2
  intro x hx
  have hx' := (F11.Iso.mem_verts _ x).mp hx
  obtain ⟨hx₁,hd,hu⟩ := Finset.mem_filter.mp hx'
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hx₁ (Finset.mem_singleton_self x)
  apply (F11.Iso.mem_verts _ _).mpr
  apply Finset.mem_filter.mpr
  have h₁ := untwisted_maps_face Q F u hx₁
  have h₂ := untwisted_maps_face Q F u hu
  change ({x} : Finset _).image T ∈ _ at h₁
  change (({x} : Finset _) ∪ t).image T ∈ _ at h₂
  rw [Finset.image_singleton] at h₁
  rw [Finset.image_union,Finset.image_singleton,he] at h₂
  refine ⟨h₁,?_,h₂⟩
  apply Finset.disjoint_singleton_left.mpr
  intro hmem
  change T x ∈ t at hmem
  rw [← he] at hmem
  obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hmem
  have hy' := F16.cpf_face_subset_verts Q.cs Q.chi _ ht hy
  have heq := untwisted_injOn Q F u hy' hv hyx
  exact (Finset.disjoint_singleton_left.mp hd) (heq ▸ hy)

def colourNegative {B : Type} (c : B → Bool) (t : Bool) (a : B →₀ ℝ) : Prop :=
  ∃ i, c i = t ∧ a = -simpleRoot i

theorem colourNegative_map {B D : Type} (e : B → D) (he : Function.Injective e) (c : B → Bool)
    (c' : D → Bool) (hc : ∀ i, c i = c' (e i)) (t : Bool) (a : B →₀ ℝ) :
    colourNegative c' t (Finsupp.mapDomain e a) ↔ colourNegative c t a := by
  classical
  have hroot (i : B) : Finsupp.mapDomain e (-simpleRoot i) = -simpleRoot (e i) := by
    change Finsupp.lmapDomain ℝ ℝ e (-simpleRoot i) = _
    rw [map_neg]; exact congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e i).symm
  constructor
  · rintro ⟨i,hi,ha⟩
    have hre : ∃ k, e k = i := by
      by_contra hn
      have hh := congrArg (fun x : D →₀ ℝ => x i) ha
      have hz : (Finsupp.mapDomain e a) i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hn
      simp [hz,simpleRoot] at hh
    obtain ⟨k,rfl⟩ := hre
    exact ⟨k,(hc k).trans hi,Finsupp.mapDomain_injective he (ha.trans (hroot k).symm)⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨e k,(hc k).symm.trans hk,hroot k⟩

open Classical in
noncomputable def restrictedAction {B G : Type} [Fintype B] [Group G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (v : G) (c : Bool) (x : CPFVtx B) : CPFVtx B :=
  if colourNegative χ.colour c x.root then ⟨x.root,F16.CoxeterSystem.geometricRepresentation cs v x.pt⟩
  else ⟨F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!c)) x.root,
    -F16.CoxeterSystem.geometricRepresentation cs v x.pt⟩

theorem action_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 x = restrictedAction Q.cs Q.chi u (jColour F) x := by
  classical
  obtain ⟨hr,hp⟩ := vertex_formula Q F u x hx
  have hn : negLabel Q F x.root ↔ colourNegative Q.chi.colour (jColour F) x.root := by
    cases F <;> rfl
  rw [hn] at hr hp
  unfold restrictedAction
  split <;> rename_i h <;> simp only [h,if_true,if_false] at hr hp <;> exact F58.ProjApi.cpfvtx_eq hr hp

noncomputable def factorActions {B G : Type} [Group G] (P : ParaPres B G) (F : F16.Refl)
    (v : ∀ j, (P.Q j).G) (x : PVtx P) : PVtx P :=
  toLex ⟨(ofLex x).1,pieceT (P.Q (ofLex x).1) (some F) (v (ofLex x).1) 1 (ofLex x).2⟩

/-- The restricted action of a reducible parabolic splits into the
untwisted actions on all of its irreducible factors. -/
theorem split_component_vmap {B G : Type} [Fintype B] [Group G] [Finite G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (P : ParaPres B G)
    (h : F49.ProdApiAuxBlock.PD cs χ P) (v : ∀ j, (P.Q j).G) :
    let X := memberK P (factorActions P F v)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
    let f := F43.Shared.amap (F49.ProdApi.iotaMap P)
    Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧
      (∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) := by
  classical
  let m := F49.ProdApi.iotaMap P
  obtain ⟨hm,hfc,_⟩ := F49.prod_cpf cs χ P h.gen h.mat h.col h.inj h.cross h.cov
  let H := F43.Transport.vmap_orbitC (cpfP P) (cpf cs χ) (factorActions P F v)
    (restrictedAction cs χ (pelt P v) (jColour F)) m (F18.cpfP_isComplex P) (F16.cpf_isComplex cs χ)
    (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      have hy := (F49.ProdApi.mem_verts_cpfP j y).1 hx
      let C := P.Q j
      have hy' := untwisted_maps_face C F (v j) ((F11.Iso.mem_verts _ y).mp hy)
      rw [Finset.image_singleton] at hy'
      exact (F49.ProdApi.mem_verts_cpfP j _).2 ((F11.Iso.mem_verts _ _).mpr hy')
    ) hm hfc (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      have hy := (F49.ProdApi.mem_verts_cpfP j y).1 hx
      let C := P.Q j
      let e := P.e j
      change CPFVtx.mk (Finsupp.mapDomain e (pieceT C (some F) (v j) 1 y).root)
          (Finsupp.mapDomain e (pieceT C (some F) (v j) 1 y).pt) =
        restrictedAction cs χ (pelt P v) (jColour F)
          ⟨Finsupp.mapDomain e y.root,Finsupp.mapDomain e y.pt⟩
      rw [action_formula C F (v j) y hy]
      unfold restrictedAction
      have hn := colourNegative_map e (h.e_inj j) C.chi.colour χ.colour (h.col j) (jColour F) y.root
      dsimp only
      rw [hn]
      split
      · rw [F49.ProdApiAuxBlock.pelt_act h]
      · rw [F49.ProdApiAuxBlock.prod_block h,F49.ProdApiAuxBlock.pelt_act h]
        apply congrArg (CPFVtx.mk _)
        exact map_neg (Finsupp.lmapDomain ℝ ℝ e) _)
  exact ⟨H.1,H.2.1⟩

/-- The point part of the translated CPF map is linear also when the
complement has several irreducible components. -/
theorem point_projection {D G : Type} [Fintype D] [Group G] [Finite G] {M : CoxeterMatrix D}
    (cs : CoxeterSystem M G) (e : D → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    ∃ P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ),
      (∀ g x, P (vec Q (ι g) x) = F16.CoxeterSystem.geometricRepresentation cs g (P x)) ∧
      ∀ (I : Finset Q.B) (c : Bool) (x : CPFVtx Q.B),
        (F58.psiJ0 Q.cs e I c x).pt = P (vec Q (if c then 1 else (I.toList.map Q.cs.simple).prod) x.pt) := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights cs
  let P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ) := ∑ i, (form Q (simpleRoot (e i))).smulRight (ω i)
  let E := Finsupp.lmapDomain ℝ ℝ e
  have hp (x : Q.B →₀ ℝ) (k : D) : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (P x) =
      form Q (simpleRoot (e k)) x := by
    simp [P,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,form,hw]
  have hid (v : D →₀ ℝ) : P (E v) = v := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero cs
    intro k
    rw [map_sub,hp]
    exact sub_eq_zero.mpr (F49.BaseApi.form_mapDomain e hM k v)
  refine ⟨P,?_,?_⟩
  · intro g x
    let n := x - E (P x)
    have ho (k : D) : form Q (simpleRoot (e k)) n = 0 := by
      dsimp only [n]; rw [map_sub]
      exact sub_eq_zero.mpr ((hp x k).symm.trans (F49.BaseApi.form_mapDomain e hM k (P x)).symm)
    have hf : vec Q (ι g) n = n := F49.BaseApi.transport_fix Q.cs cs e ι hi n ho g
    have hn : P n = 0 := by dsimp only [n]; rw [map_sub,hid,sub_self]
    have hh : E (P x) + n = x := by dsimp [n]; abel
    calc
      _ = P (grp Q (ι g) (E (P x) + n)) := congrArg (fun a => P (grp Q (ι g) a)) hh.symm
      _ = _ := by
        rw [map_add,show grp Q (ι g) n = n from hf,
          show grp Q (ι g) (E (P x)) = E (F16.CoxeterSystem.geometricRepresentation cs g (P x)) from
            F49.BaseApi.transport_apply Q.cs cs e hM ι hi g _,map_add,hid,hn,add_zero]
  · intro I c x
    apply F58.ProjApi.psi_pt Q.cs e he
    intro k
    rw [map_sub,F49.BaseApi.form_mapDomain e hM,hp]
    exact sub_self _

/-- Restriction of the ambient reflection to a negative link for an
arbitrary complementary system, including reducible and empty complements. -/
theorem parabolic_action_link_data (hnf : IsNF Q L u 1) {D G : Type} [Fintype D] [Group G] [Finite G]
    {M : CoxeterMatrix D} (cs : CoxeterSystem M G) (χ : Bicolouring cs) (e : D → Q.B)
    (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    let A := Ablk Q F u 1 L b
    let I := negativeTypes Q F u L b
    let c := jColour F
    let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
    let X := link (piece Q (some F) u 1) A
    ∃ v : G, (b⁻¹*u*b = (if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod) * ι v *
      (if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod)⁻¹) ∧ let Y := orbitC (cpf cs χ) (restrictedAction cs χ v c)
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
      (∀ τ ⊆ verts X, τ ∈ X ↔ τ.image (F43.Shared.amap φ) ∈ Y) := by
  classical
  let A := Ablk Q F u 1 L b
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k : Q.G := if c then 1 else (I.toList.map Q.cs.simple).prod
  have hI (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  have hs : InSheet Q b A := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have hs' : InSheet Q (u*b) A := negative_sheet Q F u L b hnf hnf.2.1
  have hh := (negative_sheet_stab Q F u L b hnf (b⁻¹*u*b)).1 (by
    rw [show b*(b⁻¹*u*b) = u*b by group]; exact hs')
  obtain ⟨v,hv⟩ := (F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hI cs e hr ι hi _).1 hh
  change b⁻¹*u*b = k*ι v*k⁻¹ at hv
  have hkk : k*k = 1 := F58.ProjApi.z_mul_self Q.cs Q.chi I c hI
  have hki : k⁻¹ = k := inv_eq_of_mul_eq_one_left hkk
  let w := k*b⁻¹
  have heq : w*u = ι v*w := by
    calc w*u = k*(b⁻¹*u*b)*b⁻¹ := by dsimp [w]; group
         _ = (k*k)*(ι v*(k*b⁻¹)) := by rw [hv,hki]; group
         _ = ι v*w := by rw [hkk,one_mul]
  obtain ⟨P,hact,hpt⟩ := point_projection Q cs e he hM ι hi
  let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
  have H := parabolic_link_sheets Q F u L b cs χ e he hr hM hc ι hi b hs
  have Hpt (x : CPFVtx Q.B) : (φ x).pt = P (vec Q w x.pt) := by
    change (F58.psiJ0 _ _ _ _ _).pt = _
    rw [hpt]; change P (vec Q k (vec Q b⁻¹ _)) = _
    rw [← vec_mul]
  have hp (a : D →₀ ℝ) : vec Q (Q.chi.prod (!c)) (Finsupp.mapDomain e a) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!c)) a) := by
    rw [show vec Q (Q.chi.prod (!c)) (Finsupp.mapDomain e a) = _ from
      F49.BaseApi.prod_mapDomain Q.cs Q.chi cs χ e he hM hc (!c) a]
    rw [Finset.sum_eq_zero,sub_zero]
    intro i h
    simp only [Finset.mem_filter] at h
    obtain ⟨_,hh,hi⟩ := h
    have hm : i ∈ I := by
      by_contra hn; obtain ⟨j,hj⟩ := (hr i).1 hn; exact hi j hj
    have hbad := (hI i hm).symm.trans hh
    cases hbc : c <;> simp [hbc] at hbad
  dsimp only
  refine ⟨v,hv,?_⟩
  rw [negative_link Q F u L b hnf]
  let T := pieceT Q (some F) u 1
  have ht := cpf_union Q F u (negative_face Q F u L b hnf)
  have htr := F43.Transport.vmap_orbitC (link (cpf Q.cs Q.chi) (underlying Q A)) (cpf cs χ)
    T (restrictedAction cs χ v c) φ (link_complex (F16.cpf_isComplex Q.cs Q.chi) ht)
    (F16.cpf_isComplex cs χ) (negative_link_maps Q F u L b hnf) H.1 H.2.1 (by
      intro x hx
      have hx' := (F11.Iso.mem_verts _ x).mp hx
      have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.mp hx').1 (Finset.mem_singleton_self x)
      have hrx : Finsupp.mapDomain e (φ x).root = x.root := H.2.2.1 x hx
      have htx : Finsupp.mapDomain e (φ (T x)).root = (T x).root :=
        H.2.2.1 _ (negative_link_maps Q F u L b hnf hx)
      have hn : colourNegative Q.chi.colour c x.root ↔ colourNegative χ.colour c (φ x).root := by
        rw [← hrx]; exact colourNegative_map e he _ _ hc c _
      have hlin : P (vec Q w (vec Q u x.pt)) = F16.CoxeterSystem.geometricRepresentation cs v (φ x).pt := by
        rw [Hpt,← vec_mul,heq,vec_mul,hact]
      have hT : T x = restrictedAction Q.cs Q.chi u c x := action_formula Q F u x hxv
      unfold restrictedAction at hT ⊢
      by_cases hy : colourNegative Q.chi.colour c x.root
      · rw [if_pos hy] at hT
        rw [if_pos (hn.mp hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          exact htx.trans ((congrArg CPFVtx.root hT).trans hrx.symm)
        · rw [Hpt]; exact (congrArg (fun a => P (vec Q w a)) (congrArg CPFVtx.pt hT)).trans hlin
      · rw [if_neg hy] at hT
        rw [if_neg (mt hn.mpr hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          rw [htx,show (T x).root = vec Q (Q.chi.prod (!c)) x.root from congrArg CPFVtx.root hT,← hrx,hp]
        · rw [Hpt,show (T x).pt = -vec Q u x.pt from congrArg CPFVtx.pt hT]
          change P (grp Q w (-vec Q u x.pt)) = _
          rw [map_neg,map_neg]
          exact congrArg Neg.neg hlin)
  exact ⟨htr.1,htr.2.1⟩

theorem bij_on_finite {V : Type} [DecidableEq V] (A : Finset V) (f : V → V)
    (hm : Set.MapsTo f ↑A ↑A) (hi : Set.InjOn f ↑A) : Set.BijOn f ↑A ↑A := by
  classical
  have he : A.image f = A := Finset.eq_of_subset_of_card_le
    (fun _ h => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h; exact hm ha)
    (by rw [Finset.card_image_iff.mpr hi])
  refine ⟨hm,hi,fun y hy => ?_⟩
  exact Finset.mem_image.mp (he.symm ▸ hy : y ∈ A.image f)

theorem aut_of_injective_face_map {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (hX : IsComplex X) (T : V → V)
    (hf : ∀ s ∈ X, s.image T ∈ X) (hi : Set.InjOn T ↑(verts X)) : IsSimpAut X T := by
  classical
  have hm : Set.MapsTo T ↑(verts X) ↑(verts X) := by
    intro x hx
    have h := hf _ ((F11.Iso.mem_verts _ x).mp hx)
    rw [Finset.image_singleton] at h
    exact (F11.Iso.mem_verts _ _).mpr h
  have hin {s t : Finset V} (hs : s ⊆ verts X) (ht : t ⊆ verts X) (h : s.image T = t.image T) : s = t := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem T ha)
      exact hi (ht hb) (hs ha) hba ▸ hb
    · intro a ha
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem T ha)
      exact hi (hs hb) (ht ha) hba ▸ hb
  have hall := bij_on_finite X (Finset.image T) (fun _ hs => hf _ hs) (fun _ hs _ ht he =>
    hin (F18.JoinApi.face_subset_verts X hX _ hs) (F18.JoinApi.face_subset_verts X hX _ ht) he)
  refine ⟨bij_on_finite _ _ hm hi,fun s hs => ⟨hf s,?_⟩⟩
  intro ht
  obtain ⟨t,hti,he⟩ := hall.surjOn ht
  exact hin (F18.JoinApi.face_subset_verts X hX _ hti) hs he ▸ hti

theorem factor_slice {B G : Type} [Group G] (P : ParaPres B G)
    (v : ∀ j, (P.Q j).G) (σ : Finset (PVtx P)) (j : Fin P.r) (y : CPFVtx (P.Q j).B) :
    toLex (⟨j,y⟩ : Σ j, CPFVtx (P.Q j).B) ∈ σ.image (factorActions P F v) ↔
      ∃ x, toLex (⟨j,x⟩ : Σ j, CPFVtx (P.Q j).B) ∈ σ ∧ pieceT (P.Q j) (some F) (v j) 1 x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hy
    obtain ⟨i,x,rfl⟩ := F49.ProdApi.exists_toLex a
    have hij := congrArg (fun z : PVtx P => (ofLex z).1) he
    change i = j at hij
    subst i
    refine ⟨x,ha,?_⟩
    have hs := congrArg ofLex he
    exact Sigma.mk.inj_iff.mp hs |>.2 |> eq_of_heq
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image.mpr ⟨_,hx,rfl⟩

/-- Faces of the product member are independent choices of faces of
the irreducible members. Each part carries the ordinary component piece. -/
theorem factor_partition {B G : Type} [Group G] (P : ParaPres B G) (v : ∀ j, (P.Q j).G) :
    let T := factorActions P F v
    let K := memberK P T
    (∀ a ∈ atoms (cpfP P) T, ∃ j, fibIdx a ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∧
    (∀ s ⊆ verts K, s ∈ K ↔ ∀ j, s.filter (fun a => fibIdx a.val ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∈
      orbPart P T 1 j) ∧
    ∀ j, SimpIso (orbPart P T 1 j) (piece (P.Q j) (some F) (v j) 1) := by
  classical
  let T := factorActions P F v
  have hf (s : Finset (PVtx P)) (hs : s ∈ cpfP P) : s.image T ∈ cpfP P := by
    apply (F18.mem_joinF_iff _ _).2
    intro j
    obtain ⟨t,ht,hh⟩ := (F18.mem_joinF_iff _ _).1 hs j
    refine ⟨t.image (pieceT (P.Q j) (some F) (v j) 1),untwisted_maps_face _ _ _ ht,fun y => ?_⟩
    rw [factor_slice,Finset.mem_image]
    exact exists_congr (fun x => and_congr_left (fun _ => hh x))
  have hi : Set.InjOn T (↑(verts (cpfP P))) := by
    intro a ha b hb he
    obtain ⟨j,x,rfl⟩ := F49.ProdApi.exists_toLex a
    obtain ⟨i,y,rfl⟩ := F49.ProdApi.exists_toLex b
    have hej := congrArg (fun z : PVtx P => (ofLex z).1) he
    change j = i at hej
    subst i
    have hs := congrArg ofLex he
    have hxy := untwisted_injOn (P.Q j) F (v j)
      ((F49.ProdApi.mem_verts_cpfP j x).1 ha) ((F49.ProdApi.mem_verts_cpfP j y).1 hb)
      (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)
    rw [hxy]
  have hauto := aut_of_injective_face_map _ (F18.cpfP_isComplex P) T hf hi
  have h₀ (x : PVtx P) (_ : x ∈ verts (cpfP P)) : (ofLex (T x)).1 = (1 : Equiv.Perm (Fin P.r)) (ofLex x).1 := rfl
  have h₂ (x : PVtx P) (hx : x ∈ verts (cpfP P)) : T (T x) = pact P (fun j => v j * v j) x := by
    obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
    have ht := untwisted_twice (P.Q j) F (v j) ((F49.ProdApi.mem_verts_cpfP j y).1 hx)
    exact congrArg (fun a => toLex (⟨j,a⟩ : Σ j, CPFVtx (P.Q j).B))
      (ht.trans (F58.TransApi.act_act _ _ _ _))
  exact ⟨(F18.memberK_orbit_join P T 1 _ hauto h₀ h₂).1,(F18.memberK_orbit_join P T 1 _ hauto h₀ h₂).2,fun j =>
    (F18.orbPart_fixed P T 1 j rfl (some F) (v j) 1 (fun _ _ => rfl)).1⟩

section PairTransport

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  (cs : CoxeterSystem N G) (χ : Bicolouring cs)
  (e : D → Q.B) (he : Function.Injective e)
  (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
  (hM : ∀ k l, N k l = Q.M (e k) (e l))
  (hc : ∀ k, χ.colour k = Q.chi.colour (e k))
  (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))

noncomputable abbrev twistWord : Q.G :=
  if jColour F then 1 else ((negativeTypes Q F u L b).toList.map Q.cs.simple).prod

noncomputable abbrev sheetIndex (q : G) : Q.G :=
  b * (twistWord Q F u L b * ι q * (twistWord Q F u L b)⁻¹)

noncomputable abbrev linkCoord (x : CPFVtx Q.B) : CPFVtx D :=
  F58.psiJ0 Q.cs e (negativeTypes Q F u L b) (jColour F) (act Q.cs b⁻¹ x)

def rawSheet (q : G) (t : Finset (AtomOf (CPFVtx D))) : Prop :=
  ∀ a ∈ t, ∀ y ∈ a.val, y.pt = F16.CoxeterSystem.geometricRepresentation cs q (xv χ y.root)

include he hr hM hc hi in
theorem projected_sheet_pt (hnf : IsNF Q L u 1)
    (q : G) (x : CPFVtx Q.B) (hx : x ∈ verts (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b)))) :
    x.pt = grp Q (sheetIndex Q F u L b ι q) (xv Q.chi x.root) ↔
      let y := linkCoord Q F u L b e x
      y.pt = F16.CoxeterSystem.geometricRepresentation cs q (xv χ y.root) := by
  classical
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k := twistWord Q F u L b
  let φ := linkCoord Q F u L b e
  let Y := link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b))
  let y := φ x
  let a := y.root
  let p : CPFVtx Q.B := ⟨Finsupp.mapDomain e a, grp Q (k*ι q*k⁻¹) (xv Q.chi (Finsupp.mapDomain e a))⟩
  let v := act Q.cs b p
  have hcol (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  have hsheet := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have H := parabolic_link_sheets Q F u L b cs χ e he hr hM hc ι hi b hsheet
  have ha : a ∈ aPos cs := ((F58.PsiApi.mem_verts_cpf_iff cs χ y).1 (H.1.mapsTo hx)).1
  have hroot : Finsupp.mapDomain e a = x.root := H.2.2.1 x hx
  have hv : v ∈ verts Y := by
    have hp := (F58.LinkDescApi.link_verts Q.cs Q.chi I c hcol cs χ e he hr hM hc ι hi p).2 ⟨a,ha,q,rfl⟩
    have ht := (F11.Iso.mem_verts _ _).1 hp
    have hlink := (F58.TransApi.link_image (cpf Q.cs Q.chi) (act Q.cs b) (F58.TransApi.act_injective Q.cs b)
      (fun t => by simpa only [inv_inv] using F58.TransApi.cpf_image_iff Q.cs Q.chi b⁻¹ t)
      (I.image (standardNegative Q)) {p}).1 ht
    rw [Finset.image_singleton] at hlink
    apply (F11.Iso.mem_verts _ _).2
    change {v} ∈ link _ _
    rw [canonical_negative Q F u L b hsheet]
    exact hlink
  have hv₁ : v = ⟨Finsupp.mapDomain e a,grp Q (sheetIndex Q F u L b ι q) (xv Q.chi (Finsupp.mapDomain e a))⟩ := by
    apply F58.ProjApi.cpfvtx_eq
    · rfl
    exact (vec_mul Q b (k*ι q*k⁻¹) _).symm
  have hφ : φ v = ⟨a,F16.CoxeterSystem.geometricRepresentation cs q (xv χ a)⟩ := by
    rw [hv₁]; exact H.2.2.2 q a ha
  change x.pt = _ ↔ y.pt = _
  constructor
  · intro h
    have hvx : v = x := by
      rw [hv₁]
      apply F58.ProjApi.cpfvtx_eq hroot
      simpa only [hroot] using h.symm
    rw [hvx] at hφ
    exact congrArg CPFVtx.pt hφ
  · intro h
    have hxv : x = v := H.1.injOn hx hv (by
      change φ x = φ v
      rw [hφ]
      exact F58.ProjApi.cpfvtx_eq rfl h)
    exact (congrArg CPFVtx.pt (hxv.trans hv₁)).trans (congrArg (fun r => grp Q _ (xv Q.chi r)) hroot)

theorem orbit_atom_raw_vertex {V : Type} [LinearOrder V] {X : Finset (Finset V)} {T : V → V}
    (hX : IsComplex X) {t : Finset (AtomOf V)} (ht : t ∈ orbitC X T)
    {a : AtomOf V} (ha : a ∈ t) {x : V} (hx : x ∈ a.val) : x ∈ verts X := by
  classical
  exact (F11.Iso.mem_verts _ _).2 (hX.2 _ (Finset.mem_filter.mp ht).2 _
    (Finset.singleton_subset_iff.2 (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)))

include he hr hM hc hi in
theorem projected_sheet_iff (hnf : IsNF Q L u 1) (q : G) {τ : Finset (AtomOf (CPFVtx Q.B))}
    (hτ : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b)) :
    InSheet Q (sheetIndex Q F u L b ι q) τ ↔ rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u L b e))) := by
  classical
  let φ := linkCoord Q F u L b e
  rw [negative_link Q F u L b hnf] at hτ
  have hX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u (negative_face Q F u L b hnf))
  constructor
  · intro hs a ha y hy
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (projected_sheet_pt Q F u L b cs χ e he hr hM hc ι hi hnf q x
      (orbit_atom_raw_vertex hX hτ ha' hx)).1 (hs a' ha' x hx)
  · intro hs a ha x hx
    exact (projected_sheet_pt Q F u L b cs χ e he hr hM hc ι hi hnf q x
      (orbit_atom_raw_vertex hX hτ ha hx)).2
      (hs _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem φ hx))

include cs hr hi in
theorem sheetIndex_iff (hnf : IsNF Q L u 1) (s : Q.G) :
    InSheet Q s (Ablk Q F u 1 L b) ↔ ∃ q : G, s = sheetIndex Q F u L b ι q := by
  classical
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k := twistWord Q F u L b
  have hcol (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  let d := b⁻¹*s
  have hbd : b*d = s := by simp [d]
  have h1 := negative_sheet_stab Q F u L b hnf d
  rw [hbd] at h1
  have h2 := F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hcol cs e hr ι hi d
  change d ∈ stabF Q.cs (I.image (standardNegative Q)) ↔ ∃ q : G, d = k*ι q*k⁻¹ at h2
  rw [h1,h2]
  exact exists_congr (fun q => by
    change b⁻¹*s = k*ι q*k⁻¹ ↔ s = b*(k*ι q*k⁻¹)
    exact inv_mul_eq_iff_eq_mul)

theorem block_at_time (ho : IsBlockOrder Q L tb) (τ : Finset (AtomOf (CPFVtx Q.B))) :
    InBlock Q L b τ ↔ ∃ s : Q.G, tb s = tb b ∧ InSheet Q s τ := by
  constructor
  · rintro ⟨g,hg,hs⟩
    exact ⟨g*b,((ho.1 _ _).2 (by simpa [mul_assoc] using hg)).symm,hs⟩
  · rintro ⟨s,he,hs⟩
    exact ⟨s*b⁻¹,(ho.1 _ _).1 he.symm,by simpa [mul_assoc] using hs⟩

include he hr hM hc hi in
theorem mem_M_time (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b)) :
    τ ∈ Mblk Q F u 1 L b ↔ ∃ q : G, tb (sheetIndex Q F u L b ι q) = tb b ∧
      rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u L b e))) := by
  classical
  have H := sheetIndex_iff Q F u L b cs e hr ι hi hnf
  have Hq (q : G) := projected_sheet_iff Q F u L b cs χ e he hr hM hc ι hi hnf q hτ
  constructor
  · intro h
    obtain ⟨_,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    obtain ⟨q,hq⟩ := (H (g*b)).1 (negative_sheet Q F u L b hnf hg)
    refine ⟨q,?_,(Hq q).1 (hq ▸ hs)⟩
    rw [← hq]
    exact ((ho.1 _ _).2 (by simpa [mul_assoc] using hg)).symm
  · rintro ⟨q,hb,hs⟩
    have hA := (H _).2 ⟨q,rfl⟩
    have hs' := (Hq q).2 hs
    obtain ⟨hK,hd,hU⟩ := Finset.mem_filter.mp hτ
    rw [← link_eq_M Q F u L b hnf]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hK,(block_at_time Q L tb b ho τ).2 ⟨_,hb,hs'⟩⟩,hd,
      Finset.mem_filter.mpr ⟨hU,(block_at_time Q L tb b ho _).2 ⟨_,hb,?_⟩⟩⟩
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hs' a) (hA a)

end PairTransport

section ProductCoordinates

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (e : D → Q.B) (he : Function.Injective e) (hM : ∀ i j, N i j = Q.M (e i) (e j))
  (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))

noncomputable abbrev combineVec (v : ∀ j, (P.Q j).B →₀ ℝ) : D →₀ ℝ :=
  ∑ j, (Finsupp.lmapDomain ℝ ℝ (P.e j)) (v j)

include hP in
theorem combineVec_apply (v : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) (i : (P.Q j).B) :
    combineVec P v (P.e j i) = v j i := by
  classical
  change (∑ k, Finsupp.mapDomain (P.e k) (v k)) (P.e j i) = _
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single j]
  · exact Finsupp.mapDomain_apply_of_injective (hP.e_inj j) _ _
  · intro k _ hkj
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a,ha⟩ => (hP.e_ne hkj a i) ha)
  · simp

include hP in
theorem combineVec_form (v : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) (i : (P.Q j).B) :
    F16.CoxeterMatrix.geometricForm N (simpleRoot (P.e j i)) (combineVec P v) =
      form (P.Q j) (simpleRoot i) (v j) := by
  classical
  unfold combineVec
  rw [map_sum,Finset.sum_eq_single j]
  · exact F49.BaseApi.form_mapDomain (P.e j) (hP.mat j) i _
  · intro k _ hkj
    exact F49.ProdApiAuxBlock.form_cross hP (Ne.symm hkj) _ _
  · simp

include hP hM hi in
theorem product_displacement (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (t : ∀ j, (P.Q j).G) :
    vec Q (ι (pelt P t)) q - q = Finsupp.mapDomain e
      (combineVec P (fun j => vec (P.Q j) (t j) (y j)) - combineVec P y) := by
  classical
  let E := Finsupp.lmapDomain ℝ ℝ e
  let Y := combineVec P y
  let g := pelt P t
  let n := q - E Y
  have ho (k : D) : form Q (simpleRoot (e k)) n = 0 := by
    obtain ⟨j,i,rfl⟩ := hP.cov k
    change form Q _ (q-E Y) = 0
    rw [map_sub,hy]
    exact sub_eq_zero.mpr ((combineVec_form P hP y j i).symm.trans (F49.BaseApi.form_mapDomain e hM (P.e j i) Y).symm)
  have hn : vec Q (ι g) n = n := F49.BaseApi.transport_fix Q.cs cs e ι hi _ ho g
  have ha : F16.CoxeterSystem.geometricRepresentation cs g Y = combineVec P (fun j => vec (P.Q j) (t j) (y j)) := by
    change F16.CoxeterSystem.geometricRepresentation cs g (∑ j, Finsupp.mapDomain (P.e j) (y j)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => F49.ProdApiAuxBlock.pelt_act hP t j (y j))
  have hq : E Y + n = q := by dsimp [n]; abel
  calc
    _ = grp Q (ι g) (E Y + n) - (E Y + n) := by rw [hq]
    _ = E (F16.CoxeterSystem.geometricRepresentation cs g Y) - E Y := by
      rw [map_add,show grp Q (ι g) n = n from hn,
        show grp Q (ι g) (E Y) = E (F16.CoxeterSystem.geometricRepresentation cs g Y) from
          F49.BaseApi.transport_apply Q.cs cs e hM ι hi g Y]
      abel
    _ = _ := by rw [ha,← map_sub]; rfl

include hP he hM hi in
theorem product_max_iff (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (t : ∀ j, (P.Q j).G) :
    (∀ i, (vec Q (ι (pelt P t)) q) i ≤ q i) ↔
      ∀ j i, (vec (P.Q j) (t j) (y j)) i ≤ y j i := by
  have hd := product_displacement Q P hP e hM ι hi q y hy t
  have heq (j : Fin P.r) (i : (P.Q j).B) := congrArg (fun x : Q.B →₀ ℝ => x (e (P.e j i))) hd
  simp only [Finsupp.sub_apply,Finsupp.mapDomain_apply_of_injective he,combineVec_apply P hP] at heq
  constructor
  · intro h j i
    exact sub_nonpos.mp ((heq j i) ▸ sub_nonpos.mpr (h _))
  · intro h i
    by_cases hmem : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hmem
      obtain ⟨j,a,rfl⟩ := hP.cov k
      exact sub_nonpos.mp ((heq j a).symm ▸ sub_nonpos.mpr (h j a))
    · have hz := congrArg (fun x : Q.B →₀ ℝ => x i) hd
      change (vec Q (ι (pelt P t)) q) i - q i = (Finsupp.mapDomain e _) i at hz
      rw [Finsupp.mapDomain_of_notMem_range _ _ hmem] at hz
      exact sub_nonpos.mp hz.le

open Classical in
noncomputable def faceRoots {B : Type} (t : Finset (AtomOf (CPFVtx B))) : Finset (B →₀ ℝ) :=
  (t.biUnion AtomOf.val).image CPFVtx.root

theorem mem_faceRoots {B : Type} (s : Finset (AtomOf (CPFVtx B))) (r : B →₀ ℝ) :
    r ∈ faceRoots s ↔ ∃ a ∈ s, ∃ x ∈ a.val, x.root = r := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨a,ha,x,hx,rfl⟩
  · rintro ⟨a,ha,x,hx,rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)

def fixesRoots (g : Q.G) (rs : Finset (Q.B →₀ ℝ)) : Prop :=
  ∀ r ∈ rs, vec Q g (lam Q r) = lam Q r

theorem fixes_faceRoots (g : Q.G) (t : Finset (AtomOf (CPFVtx Q.B))) :
    fixesRoots Q g (faceRoots t) ↔ ∀ a ∈ t, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root := by
  constructor
  · exact fun h a ha x hx => h _ ((mem_faceRoots _ _).2 ⟨a,ha,x,hx,rfl⟩)
  · intro h r hr
    obtain ⟨a,ha,x,hx,rfl⟩ := (mem_faceRoots _ _).1 hr
    exact h a ha x hx

theorem fixes_negative_iff (g : Q.G) :
    fixesRoots Q g (faceRoots (Ablk Q F u 1 L b)) ↔ g ∈ parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ := by
  classical
  let I := negativeTypes Q F u L b
  have heq : fixesRoots Q g (faceRoots (Ablk Q F u 1 L b)) ↔
      ∀ i ∈ I, vec Q g (lam Q (-simpleRoot i)) = lam Q (-simpleRoot i) := by
    rw [fixes_faceRoots]
    constructor
    · intro h i hi
      obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
      simpa only [← hr] using h a ha x hx
    · intro h a ha x hx
      obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
      rw [hr]
      exact h i ((mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩)
  rw [heq]
  let c := cw Q
  have hstab := in_stab_negative Q (I := I) (h := c*g*c⁻¹)
  rw [negative_stabilizer,F49.OptStab.mem_map_conj] at hstab
  have h1 : c⁻¹*(c*g*c⁻¹)*c = g := by group
  change (c⁻¹*(c*g*c⁻¹)*c ∈ parabolic Q.cs (↑I)ᶜ ↔ _) at hstab
  rw [h1] at hstab
  rw [hstab]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  change vec Q g (vec Q c _) = vec Q c _ ↔ vec Q (c*g*c⁻¹) _ = _
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  rw [vec_mul,vec_mul,hc]
  constructor
  · intro h
    rw [h,← vec_mul,show c*c = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false]
    simp [vec,grp]
  · intro h
    have hh := congrArg (vec Q c⁻¹) h
    rw [vec_inv,hc] at hh
    exact hh

def maximalFor (q : Q.B →₀ ℝ) (rs : Finset (Q.B →₀ ℝ)) : Prop :=
  ∀ g, fixesRoots Q g rs → ∀ i, (vec Q g q) i ≤ q i

theorem new_iff_maximalFor (ho : IsBlockOrder Q L tb)
    {s : Finset (AtomOf (CPFVtx Q.B))} (hs : s ∈ Ublk Q F u 1 L b) (E : Q.B →₀ ℝ)
    (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    s ∉ Kbefore Q F u 1 L tb b ↔ maximalFor Q (vec Q (b*cw Q)⁻¹ E) (faceRoots s) := by
  classical
  obtain ⟨z,hz⟩ := exists_min_frame Q L b
  refine (new_iff_stabilizer_max Q F u L tb b z ho hz hs E hdom hE).trans ?_
  have h := sheet_vector Q L b z (g := 1) (parabolic Q.cs ↑L).one_mem hz E (fun v hv => (hE v).2 hv)
  simp only [one_mul] at h
  change (∀ g, _ → ∀ i, (vec Q g (vec Q z⁻¹ E)) i ≤ (vec Q z⁻¹ E) i) ↔ _
  rw [h]
  exact forall_congr' (fun g => imp_congr_left (fixes_faceRoots Q g s).symm)

include hP he hM hi in
theorem product_fixes_iff (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (t : ∀ j, (P.Q j).G) :
    vec Q (ι (pelt P t)) q = q ↔ ∀ j, vec (P.Q j) (t j) (y j) = y j := by
  have hd := product_displacement Q P hP e hM ι hi q y hy t
  constructor
  · intro h j
    rw [h,sub_self,eq_comm] at hd
    have H : combineVec P (fun j => vec (P.Q j) (t j) (y j)) - combineVec P y = 0 :=
      Finsupp.mapDomain_injective he (by rwa [Finsupp.mapDomain_zero])
    ext i
    have h'' := congrArg (fun x : D →₀ ℝ => x (P.e j i)) H
    simpa only [Finsupp.sub_apply,combineVec_apply P hP,Finsupp.zero_apply,sub_eq_zero] using h''
  · intro h
    rw [show (fun j => vec (P.Q j) (t j) (y j)) = y from funext h,sub_self,Finsupp.mapDomain_zero] at hd
    exact sub_eq_zero.mp hd

include hP he hM hi in
theorem product_fixes_label (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (t : ∀ j, (P.Q j).G) (j : Fin P.r) (r : (P.Q j).B →₀ ℝ) :
    vec Q (ι (pelt P t)) (lam Q (Finsupp.mapDomain (e ∘ P.e j) r)) =
      lam Q (Finsupp.mapDomain (e ∘ P.e j) r) ↔ vec (P.Q j) (t j) (lam (P.Q j) r) = lam (P.Q j) r := by
  classical
  let y := Function.update (fun k : Fin P.r => (0 : (P.Q k).B →₀ ℝ)) j (lam (P.Q j) r)
  have he' : Function.Injective (e ∘ P.e j) := he.comp (hP.e_inj j)
  have hy (k : Fin P.r) (i : (P.Q k).B) :
      form Q (simpleRoot (e (P.e k i))) (lam Q (Finsupp.mapDomain (e ∘ P.e j) r)) =
      form (P.Q k) (simpleRoot i) (y k) := by
    by_cases hh : k = j
    · subst k
      simp only [y,Function.update_self,form_label,hP.col,hc]
      exact congrArg (fun x : ℝ => if Q.chi.colour (e (P.e j i)) then x/2 else -(x/2))
        (Finsupp.mapDomain_apply_of_injective he' r i)
    · have hz : (Finsupp.mapDomain (e ∘ P.e j) r) (e (P.e k i)) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a,ha⟩ => hP.e_ne (Ne.symm hh) a i (he ha))
      simp [y,Function.update_of_ne hh,form_label,hz] <;> split <;> norm_num <;> exact hz
  rw [product_fixes_iff Q P hP e he hM ι hi _ y hy t]
  constructor
  · exact fun h => by simpa [y] using h j
  · intro h k
    by_cases hh : k = j
    · subst k; simpa [y] using h
    · simp [y,Function.update_of_ne hh,vec]

theorem fixes_union_iff (g : Q.G) (a b : Finset (AtomOf (CPFVtx Q.B))) :
    fixesRoots Q g (faceRoots (a ∪ b)) ↔ fixesRoots Q g (faceRoots a) ∧ fixesRoots Q g (faceRoots b) := by
  classical
  simp only [fixes_faceRoots,Finset.mem_union]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

include hP he hM hi in
theorem product_face_max (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (hrange : ι.range = parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ)
    (hsur : Function.Surjective (pelt P))
    (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (τ : Finset (AtomOf (CPFVtx Q.B))) (rs : ∀ j, Finset ((P.Q j).B →₀ ℝ))
    (hlabels : ∀ r, r ∈ faceRoots τ ↔ ∃ j, ∃ s ∈ rs j, Finsupp.mapDomain (e ∘ P.e j) s = r) :
    maximalFor Q q (faceRoots (Ablk Q F u 1 L b ∪ τ)) ↔ ∀ j, maximalFor (P.Q j) (y j) (rs j) := by
  classical
  have hfix (t : ∀ j, (P.Q j).G) :
      fixesRoots Q (ι (pelt P t)) (faceRoots τ) ↔ ∀ j, fixesRoots (P.Q j) (t j) (rs j) := by
    constructor
    · intro H j r hr
      apply (product_fixes_label Q P hP e he hM ι hi hc t j r).1
      exact H _ ((hlabels _).2 ⟨j,r,hr,rfl⟩)
    · intro H r hr
      obtain ⟨j,s,hs,rfl⟩ := (hlabels _).1 hr
      exact (product_fixes_label Q P hP e he hM ι hi hc t j s).2 (H j s hs)
  constructor
  · intro H j g hfixj
    let t := Function.update (fun k : Fin P.r => (1 : (P.Q k).G)) j g
    have hneg : fixesRoots Q (ι (pelt P t)) (faceRoots (Ablk Q F u 1 L b)) := by
      rw [fixes_negative_iff,← hrange]; exact ⟨_,rfl⟩
    have hbody : ∀ k, fixesRoots (P.Q k) (t k) (rs k) := by
      intro k
      by_cases hh : k = j
      · subst k; simpa [t] using hfixj
      · intro r hr
        simp [t,Function.update_of_ne hh,vec,grp]
    have hh := H _ ((fixes_union_iff Q _ _ _).2 ⟨hneg,(hfix t).2 hbody⟩)
    simpa [t] using (product_max_iff Q P hP e he hM ι hi q y hy t).1 hh j
  · intro H g hg
    obtain ⟨hneg,hbody⟩ := (fixes_union_iff Q _ _ _).1 hg
    rw [fixes_negative_iff,← hrange] at hneg
    obtain ⟨g',rfl⟩ := hneg
    obtain ⟨t,rfl⟩ := hsur g'
    exact (product_max_iff Q P hP e he hM ι hi q y hy t).2
      (fun j => H j (t j) ((hfix t).1 hbody j))

end ProductCoordinates

section FactorChart

variable {D G : Type} [Group G] (P : ParaPres D G) (v : ∀ j, (P.Q j).G)

def familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) : Finset (Σₗ j, V j) := (Finset.univ.sigma s).map toLex.toEmbedding

theorem mem_familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) (j : Fin r) (x : V j) :
    toLex (⟨j,x⟩ : Σ j, V j) ∈ familyPack s ↔ x ∈ s j := by
  change toLex.toEmbedding ⟨j,x⟩ ∈ (Finset.univ.sigma s).map toLex.toEmbedding ↔ _
  rw [Finset.mem_map']
  simp

theorem familyPack_mem_iff {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (s : ∀ j, Finset (V j)) :
    familyPack s ∈ joinF K ↔ ∀ j, s j ∈ K j := by
  rw [F18.mem_joinF_iff]
  constructor
  · intro h j
    obtain ⟨t,ht,hh⟩ := h j
    rwa [show s j = t from Finset.ext (fun x => (mem_familyPack s j x).symm.trans (hh x))]
  · exact fun h j => ⟨s j,h j,mem_familyPack s j⟩

noncomputable abbrev atomTag (x : Σₗ j, AtomOf (CPFVtx (P.Q j).B)) : AtomOf (PVtx P) :=
  ⟨(ofLex x).2.val.map (F18.PieceFix.pfib P (ofLex x).1)⟩

theorem tag_mem_verts (j : Fin P.r) (a : AtomOf (CPFVtx (P.Q j).B))
    (ha : a ∈ verts (piece (P.Q j) (some F) (v j) 1)) :
    atomTag P (toLex ⟨j,a⟩) ∈ verts (memberK P (factorActions P F v)) := by
  have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
  have hv := F18.JoinApi.face_subset_verts _ (F16.cpf_isComplex _ _) a.val (F16.atoms_spec _ _ _ hat).1
  exact (F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 ((F18.JoinApi.map_mem_atoms_iff _ _ _ _
    (F18.PieceFix.pfib P j) (F18.PieceFix.fib_face_iff P j) (fun _ _ => rfl) hv).2 hat)

theorem factor_tag_bij :
    let K := fun j => piece (P.Q j) (some F) (v j) 1
    let Y := memberK P (factorActions P F v)
    Set.BijOn (atomTag P) (↑(verts (joinF K))) (↑(verts Y)) := by
  classical
  intro K Y
  have hK (j) : IsComplex (K j) := piece_complex _ F _ 1
  constructor
  · rintro ⟨j,a⟩ h
    exact tag_mem_verts F P v j a ((F18.mem_verts_joinF K hK _ _).1 h)
  constructor
  · rintro ⟨j,a⟩ ha ⟨k,d⟩ hd heq
    obtain ⟨x,hx⟩ := (F16.atoms_spec _ _ _ ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).1
      ((F18.mem_verts_joinF K hK _ _).1 ha))).2.1
    have He : a.val.map (F18.PieceFix.pfib P j) = d.val.map (F18.PieceFix.pfib P k) := congrArg AtomOf.val heq
    have hx' := Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx
    rw [He] at hx'
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx'
    have hjk : k = j := congrArg (fun s : PVtx P => (ofLex s).1) he
    subst k
    obtain rfl : a = d := by cases a; cases d; exact congrArg AtomOf.mk (Finset.map_injective _ He)
    rfl
  · intro a ha
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
    obtain ⟨j,hj⟩ := (factor_partition F P v).1 _ hat
    let S := verts (cpf (P.Q j).cs (P.Q j).chi)
    let E := F18.PieceFix.pfib P j
    have hv := F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) a.val (F16.atoms_spec _ _ _ hat).1
    have hsub : a.val ⊆ S.map E := (F18.PieceFix.subset_map_iff_fibIdx P 1 j rfl _ hv).2 hj
    let s := a.val.preimage E E.injective.injOn
    have hm : s.map E = a.val := F18.JoinApi.map_preimage_of_subset E hsub
    have hs : s ⊆ S := by
      intro x hx
      exact (Finset.mem_map' E).1 (hsub (Finset.mem_preimage.mp hx))
    have hact : ∀ x ∈ S, factorActions P F v (E x) = E (pieceT (P.Q j) (some F) (v j) 1 x) :=
      fun _ _ => rfl
    have hs' := (F18.JoinApi.map_mem_atoms_iff _ _ _ _ E (F18.PieceFix.fib_face_iff P j) hact hs).1
      (by rw [hm]; exact hat)
    exact ⟨toLex ⟨j,⟨s⟩⟩,(F18.mem_verts_joinF K hK _ _).2 ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 hs'),
      by cases a; exact congrArg AtomOf.mk hm⟩

theorem pack_union (t : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) :
    ((familyPack t).image (atomTag P)).biUnion AtomOf.val = familyPack (fun j => (t j).biUnion AtomOf.val) := by
  classical
  ext z
  obtain ⟨j,x,rfl⟩ := F49.ProdApi.exists_toLex z
  rw [mem_familyPack]
  constructor
  · intro hz
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨⟨k,c⟩,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    have hkj : k = j := congrArg (fun z : PVtx P => (ofLex z).1) he
    subst k
    have hyx : y = x := (F18.PieceFix.pfib P j).injective he
    exact Finset.mem_biUnion.mpr ⟨c,(mem_familyPack t j c).1 hc,hyx ▸ hy⟩
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (atomTag P) ((mem_familyPack t j a).2 ha),
      Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx⟩

theorem orbit_face_of_supported {V : Type} [LinearOrder V] {X : Finset (Finset V)} {T : V → V}
    {t : Finset (AtomOf V)} (ht : t ⊆ verts (orbitC X T)) :
    t ∈ orbitC X T ↔ t.biUnion AtomOf.val ∈ X := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun a ha => ?_),h⟩
    exact Finset.mem_map.mpr ⟨a.val,(F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (ht ha),by cases a; rfl⟩

theorem factor_tag_faces :
    let K := fun j => piece (P.Q j) (some F) (v j) 1
    let Y := memberK P (factorActions P F v)
    ∀ t ⊆ verts (joinF K), t ∈ joinF K ↔ t.image (atomTag P) ∈ Y := by
  classical
  intro K Y t ht
  let emb (j : Fin P.r) : AtomOf (CPFVtx (P.Q j).B) ↪ (Σₗ j, AtomOf (CPFVtx (P.Q j).B)) :=
    ⟨fun a => toLex ⟨j,a⟩,fun _ _ he => F18.JoinApi.toLex_mk_inj_same.mp he⟩
  let ts (j : Fin P.r) := t.preimage (emb j) (emb j).injective.injOn
  have hp : t = familyPack ts := by
    ext ⟨j,a⟩
    exact (Finset.mem_preimage (f := emb j)).symm.trans (mem_familyPack ts j a).symm
  have hs (j) : ts j ⊆ verts (K j) := fun a ha =>
    (F18.mem_verts_joinF K (fun k => piece_complex _ F _ 1) j a).1 (ht ((Finset.mem_preimage (f := emb j)).mp ha))
  have hm : t.image (atomTag P) ⊆ verts Y := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (factor_tag_bij F P v).mapsTo (ht hx)
  refine Iff.trans ?_ (orbit_face_of_supported hm).symm
  rw [hp,familyPack_mem_iff]
  have fac := forall_congr' (fun j => orbit_face_of_supported (hs j))
  refine fac.trans ((familyPack_mem_iff (fun j => cpf (P.Q j).cs (P.Q j).chi) _).symm.trans ?_)
  apply Iff.of_eq
  apply congrArg (fun q => q ∈ cpfP P)
  refine (pack_union P ts).symm.trans ?_
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_image]

end FactorChart

section JointChart

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (v : ∀ j, (P.Q j).G)

noncomputable abbrev chartMap (p : Σₗ j, AtomOf (CPFVtx (P.Q j).B)) : AtomOf (CPFVtx D) :=
  F43.Shared.amap (F49.ProdApi.iotaMap P) (atomTag P p)

include hP in
theorem joint_chart :
    let K := joinF (fun j => piece (P.Q j) (some F) (v j) 1)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
    Set.BijOn (chartMap P) (↑(verts K)) (↑(verts Y)) ∧ (∀ t ⊆ verts K, t ∈ K ↔ t.image (chartMap P) ∈ Y) := by
  intro K Y
  obtain ⟨hbij,hface⟩ := split_component_vmap F cs χ P hP v
  have htag := factor_tag_bij F P v
  refine ⟨hbij.comp htag,fun t ht => ?_⟩
  rw [factor_tag_faces F P v t ht,hface]
  · rw [Finset.image_image]; rfl
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact htag.mapsTo (ht hx)

noncomputable abbrev cpfInc (j : Fin P.r) (x : CPFVtx (P.Q j).B) : CPFVtx D :=
  ⟨Finsupp.mapDomain (P.e j) x.root,Finsupp.mapDomain (P.e j) x.pt⟩

theorem chartMap_mem (j : Fin P.r) (a : AtomOf (CPFVtx (P.Q j).B)) (y : CPFVtx D) :
    y ∈ (chartMap P (toLex ⟨j,a⟩)).val ↔ ∃ x ∈ a.val, cpfInc P j x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image_of_mem (F49.ProdApi.iotaMap P) (Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx)

include hP in
theorem chart_pt (t : ∀ j, (P.Q j).G) (j : Fin P.r) (x : CPFVtx (P.Q j).B) :
    (cpfInc P j x).pt = F16.CoxeterSystem.geometricRepresentation cs (pelt P t) (xv χ (cpfInc P j x).root) ↔
      x.pt = grp (P.Q j) (t j) (xv (P.Q j).chi x.root) := by
  change Finsupp.mapDomain (P.e j) x.pt = F16.CoxeterSystem.geometricRepresentation cs (pelt P t) (xv χ (Finsupp.mapDomain (P.e j) x.root)) ↔ _
  rw [F49.ProdApiAuxBlock.xv_block hP,F49.ProdApiAuxBlock.pelt_act hP]
  exact (Finsupp.mapDomain_injective (hP.e_inj j)).eq_iff

include hP in
theorem chart_sheet_iff (t : ∀ j, (P.Q j).G) (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) :
    rawSheet cs χ (pelt P t) ((familyPack as).image (chartMap P)) ↔ ∀ j, InSheet (P.Q j) (t j) (as j) := by
  classical
  constructor
  · intro H j a ha x hx
    apply (chart_pt P hP t j x).1
    exact H _ (Finset.mem_image_of_mem _ ((mem_familyPack as j a).2 ha)) _
      ((chartMap_mem P j a _).2 ⟨x,hx,rfl⟩)
  · intro H a ha y hy
    obtain ⟨⟨j,d⟩,hd,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := (chartMap_mem P j d _).1 hy
    exact (chart_pt P hP t j x).2 (H j d ((mem_familyPack as j d).1 hd) x hx)

theorem chart_roots (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) (r : D →₀ ℝ) :
    r ∈ faceRoots ((familyPack as).image (chartMap P)) ↔
      ∃ j, ∃ a ∈ faceRoots (as j), Finsupp.mapDomain (P.e j) a = r := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs,y,hy,rfl⟩ := (mem_faceRoots _ _).1 h
    obtain ⟨⟨j,c⟩,hc,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨x,hx,rfl⟩ := (chartMap_mem P j c _).1 hy
    exact ⟨j,x.root,(mem_faceRoots _ _).2 ⟨c,(mem_familyPack as j c).1 hc,x,hx,rfl⟩,rfl⟩
  · rintro ⟨j,r,hr,rfl⟩
    obtain ⟨c,hc,x,hx,rfl⟩ := (mem_faceRoots _ _).1 hr
    exact (mem_faceRoots _ _).2 ⟨_,Finset.mem_image_of_mem _ ((mem_familyPack as j c).2 hc),_,
      (chartMap_mem P j c _).2 ⟨x,hx,rfl⟩,rfl⟩

theorem amap_roots {B₀ B₁ : Type} (φ : CPFVtx B₀ → CPFVtx B₁) (e : B₁ → B₀) (s : Finset (AtomOf (CPFVtx B₀)))
    (hr : ∀ a ∈ s, ∀ x ∈ a.val, Finsupp.mapDomain e (φ x).root = x.root) (r : B₀ →₀ ℝ) :
    r ∈ faceRoots s ↔ ∃ q ∈ faceRoots (s.image (F43.Shared.amap φ)), Finsupp.mapDomain e q = r := by
  classical
  constructor
  · intro H
    obtain ⟨a,ha,x,hx,rfl⟩ := (mem_faceRoots _ _).1 H
    exact ⟨_,(mem_faceRoots _ _).2 ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem φ hx,rfl⟩,hr a ha x hx⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨a,ha,x,hx,rfl⟩ := (mem_faceRoots _ _).1 hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_faceRoots _ _).2 ⟨d,hd,y,hy,(hr d hd y hy).symm⟩

end JointChart

section ComponentProofs

/-- Dimension of a finite family join, including the empty family. -/
theorem dim_joinFamily {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (hK : ∀ j, IsComplex (K j)) :
    dim (F18.joinF K) = (∑ j, (dim (K j) + 1)) - 1 := by
  classical
  have hsup : (F18.joinF K).sup Finset.card = ∑ j, (K j).sup Finset.card := by
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_map,Finset.card_sigma]
      exact Finset.sum_le_sum (fun j _ => Finset.le_sup (f := Finset.card) (Fintype.mem_piFinset.mp ht j))
    · have top (j : Fin r) : ∃ t ∈ K j, (K j).sup Finset.card = t.card := by
        obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (K j) Finset.card ⟨∅,(hK j).1⟩
        exact ⟨t,ht,le_antisymm (Finset.sup_le hm) (Finset.le_sup ht)⟩
      choose t ht hcard using top
      have hm : (Finset.univ.sigma t).map toLex.toEmbedding ∈ F18.joinF K :=
        Finset.mem_image.mpr ⟨t,Fintype.mem_piFinset.mpr ht,rfl⟩
      have hh := Finset.le_sup (f := Finset.card) hm
      simpa only [Finset.card_map,Finset.card_sigma,hcard] using hh
  simp [dim,hsup]

theorem normalize_at_vector_dom (v : Q.G) (q : Q.B →₀ ℝ) (hv : vec Q v q = q)
    (hfix : ∀ x, vec Q v x = x → ∀ g : Q.G, vec Q g q = q → vec Q g x = x) :
    ∃ w : Q.G, ∃ S : Finset Q.B,
      vec Q w q ∈ F8.closedChamber Q.M ∧ IsNF Q S (w*v*w⁻¹) 1 ∧
      (∀ g : Q.G, g ∈ parabolic Q.cs ↑S ↔ vec Q (w⁻¹*g*w) q = q) := by
  classical
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs q
  let S := (F9.wallIndices Q.M (vec Q w q)).toFinset
  have hstab (g : Q.G) : g ∈ parabolic Q.cs ↑S ↔ vec Q g (vec Q w q) = vec Q w q := by
    have h := F9.Glue.fix_iff_mem_parabolic Q.cs hw g
    change g ∈ F9.parabolic Q.cs (↑S) ↔ _
    rw [show (↑S : Set Q.B) = F9.wallIndices Q.M (vec Q w q) by simp [S]]
    exact h.symm
  have hv' : w*v*w⁻¹ ∈ parabolic Q.cs ↑S := by
    apply (hstab _).2
    rw [mul_assoc,vec_mul,vec_mul,vec_inv,hv]
  refine ⟨w,S,hw,⟨fun _ => Iff.rfl,hv',?_⟩,fun g => (hstab g).trans (fixed_conj Q g w q).symm⟩
  intro x
  have hd : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  change vec Q (w*v*w⁻¹) (dlin Q 1 x) = x ↔ _
  rw [hd]
  constructor
  · intro h
    refine ⟨?_,rfl⟩
    have hx : vec Q v (vec Q w⁻¹ x) = vec Q w⁻¹ x :=
      (fixed_conj Q v w⁻¹ x).1 (by simpa only [inv_inv] using h)
    intro i hi
    let g := Q.cs.simple i
    have hg : g ∈ parabolic Q.cs ↑S :=
      Subgroup.subset_closure ⟨i,hi,rfl⟩
    have hh := hfix _ hx (w⁻¹*g*w) ((fixed_conj Q g w q).2 ((hstab g).1 hg))
    have hwx : vec Q w (vec Q w⁻¹ x) = x :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
    simpa only [hwx] using (fixed_conj Q g w (vec Q w⁻¹ x)).1 hh
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q S hs hv'

/-- A block admits a numerical tie-breaking order on its left parabolic cosets. -/
theorem exists_block_order : ∃ tb : Q.G → ℕ, IsBlockOrder Q L tb := by
  classical
  letI := Fintype.ofFinite Q.G
  let H := parabolic Q.cs (↑L : Set Q.B)
  let D (x : Q.G) := Finset.univ.filter (fun y : Q.G => y*x⁻¹ ∈ H)
  have memD (x y : Q.G) : y ∈ D x ↔ y*x⁻¹ ∈ H := by simp [D]
  have same (x y : Q.G) : D x = D y ↔ y*x⁻¹ ∈ H := by
    constructor
    · intro h
      apply (memD x y).1
      rw [h]
      exact (memD y y).2 (by simp)
    · intro hy
      ext v
      rw [memD,memD]
      constructor
      · intro hv
        have ht := H.mul_mem hv (H.inv_mem hy)
        simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using ht
      · intro hv
        have ht := H.mul_mem hv hy
        simpa only [mul_assoc,inv_mul_cancel_left] using ht
  have hkap_le (x y : Q.G) (h : y*x⁻¹ ∈ H) : kap Q L x ≤ kap Q L y := by
    obtain ⟨z,⟨g,hg,hz⟩,hm⟩ := exists_min_frame Q L y
    rw [← hm]
    apply Nat.sInf_le
    exact ⟨g*(y*x⁻¹),H.mul_mem hg h, congrArg Q.cs.length (by rw [hz]; group)⟩
  let M := Fintype.card (Finset Q.G)
  let key (x : Q.G) := Fintype.equivFin (Finset Q.G) (D x)
  let tb (x : Q.G) := kap Q L x * M + (key x).val
  have hlt (x y : Q.G) (h : kap Q L x < kap Q L y) : tb x < tb y := by
    calc
      tb x < (kap Q L x + 1)*M := by
        dsimp only [tb]
        rw [Nat.add_mul,one_mul]
        exact Nat.add_lt_add_left (key x).isLt _
      _ ≤ kap Q L y * M := Nat.mul_le_mul_right M h
      _ ≤ tb y := Nat.le_add_right _ _
  refine ⟨tb,fun x y => ?_,hlt⟩
  constructor
  · intro he
    have hk : kap Q L x = kap Q L y := le_antisymm
      (le_of_not_gt (fun h => (hlt y x h).ne he.symm)) (le_of_not_gt (fun h => (hlt x y h).ne he))
    apply (same x y).1
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    change (key x).val = (key y).val
    change kap Q L x * M + _ = kap Q L y * M + _ at he
    rw [hk] at he
    exact Nat.add_left_cancel he
  · intro hy
    have hk := le_antisymm (hkap_le x y hy) (hkap_le y x (by
      simpa only [mul_inv_rev,inv_inv] using H.inv_mem hy))
    dsimp only [tb,key]
    rw [hk,(same x y).2 hy]

/-- The transverse vector can be evaluated at the frame of any sheet
representative in a block. -/
theorem new_iff_sheet_max (ho : IsBlockOrder Q L tb)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    let q := vec Q (b*cw Q)⁻¹ E
    σ ∉ Kbefore Q F u 1 L tb b ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g q) i ≤ q i := by
  obtain ⟨z,hz⟩ := exists_min_frame Q L b
  have hq := sheet_vector Q L b z ((parabolic Q.cs ↑L).one_mem) hz E (fun g hg => (hE g).2 hg)
  simp only [one_mul] at hq
  simpa only [hq] using (new_iff_stabilizer_max Q F u L tb b z ho hz hσ E hc hE)

theorem normalize_component_dom (hnf : IsNF Q L u 1) (C : CoxFactor)
    (v : C.G) (q : C.B →₀ ℝ) (hv : vec C v q = q)
    (j : (C.B →₀ ℝ) → (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (vec C g x) = vec Q (ι g) (j x))
    (hu : ∀ x, j (vec C v x) = vec Q u (j x))
    (hs : ∀ g, vec C g q = q → ι g ∈ parabolic Q.cs ↑L) :
    ∃ w : C.G, ∃ S : Finset C.B, vec C w q ∈ F8.closedChamber C.M ∧ IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ vec C (w⁻¹*g*w) q = q) := by
  apply normalize_at_vector_dom C v q hv
  intro x hx g hg
  have h : pLin Q u 1 (j x) = j x := by
    change vec Q u (Finsupp.mapDomain id (j x)) = _
    rw [Finsupp.mapDomain_id,← hu,hx]
  apply hj
  rw [ha]
  exact parabolic_fixes Q L ((hnf.2.2 _).1 h).1 (hs g hg)

theorem restricted_normal_form_at (hnf : IsNF Q L u 1) (C : CoxFactor) (v : C.G)
    (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (vec C g x) = vec Q (ι g) (j x))
    (hu : ∀ x, j (vec C v x) = vec Q u (j x))
    (hdisp : ∀ i E, vec Q (ι (C.cs.simple i)) E - E ∈ j.range) :
    ∀ (E : Q.B →₀ ℝ) (q : C.B →₀ ℝ),
    (∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) →
    (∀ a, form C a q = form Q (j a) E) →
    ∃ w : C.G, ∃ S : Finset C.B, vec C w q ∈ F8.closedChamber C.M ∧ IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, vec C g (vec C w q) = vec C w q ↔ g ∈ parabolic C.cs ↑S) ∧
      ∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ ι (w⁻¹*g*w) ∈ parabolic Q.cs ↑L := by
  classical
  intro E q hE hq
  have he := (hE u).2 hnf.2.1
  have hf (g : C.G) : vec C g q = q ↔ ι g ∈ parabolic Q.cs ↑L := by
    rw [← hE]
    have h (a : C.B →₀ ℝ) : form C a (vec C g q) = form Q (j a) (vec Q (ι g) E) := by
      rw [← form_move,hq,ha,map_inv,form_move]
    constructor
    · intro hg
      let t := vec Q (ι g) E - E
      obtain ⟨a,hat⟩ := displacement Q C ι j.range hdisp g E
      change j a = t at hat
      by_contra hn
      have hpos := F8.geometricForm_pos Q.cs t (sub_ne_zero.mpr hn)
      change 0 < form Q t (vec Q (ι g) E - E) at hpos
      rw [← hat,map_sub,← h,hg,hq,sub_self] at hpos
      exact (lt_irrefl _ hpos)
    · intro hg
      exact eq_of_pairings C _ _ (fun a => by rw [h,hg,hq])
  have hv : vec C v q = q := by
    apply eq_of_pairings C
    intro a
    have ht := hu (vec C v⁻¹ a)
    rw [show vec C v (vec C v⁻¹ a) = a from
      F16.Glue.geometricRepresentation_apply_inv_apply C.cs v a] at ht
    calc
      form C a (vec C v q) = form C (vec C v⁻¹ a) q := (form_move C v a q).symm
      _ = form Q (j (vec C v⁻¹ a)) E := hq _
      _ = form Q (vec Q u (j (vec C v⁻¹ a))) (vec Q u E) :=
        (F16.Glue.geometricForm_geometricRepresentation Q.cs u _ _).symm
      _ = form C a q := by rw [he,← ht,hq]
  obtain ⟨w,S,hw,hn,hs⟩ := normalize_component_dom Q u L hnf C v q hv j hj ι ha hu (fun g h => (hf g).1 h)
  exact ⟨w,S,hw,hn,fun g => (fixed_conj C g w q).symm.trans (hs g).symm,
    fun g => (hs g).trans (hf _)⟩

theorem parabolic_component_nf_at (hnf : IsNF Q L u 1) (C : CoxFactor) (e : C.B → Q.B)
    (hein : Function.Injective e) (hM : ∀ i j, C.M i j = Q.M (e i) (e j))
    (ι : C.G →* Q.G) (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i)) (z : Q.G) (v : C.G)
    (hv : ∀ a, vec Q (z⁻¹*u*z) (Finsupp.mapDomain e a) = Finsupp.mapDomain e (vec C v a)) :
    ∀ (E : Q.B →₀ ℝ) (q : C.B →₀ ℝ),
    (∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) →
    (∀ k, form C (simpleRoot k) q = form Q (simpleRoot (e k)) (vec Q z⁻¹ E)) →
    ∃ w : C.G, ∃ S : Finset C.B, vec C w q ∈ F8.closedChamber C.M ∧ IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, vec C g (vec C w q) = vec C w q ↔ g ∈ parabolic C.cs ↑S) ∧
      ∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ z * ι (w⁻¹*g*w) * z⁻¹ ∈ parabolic Q.cs ↑L := by
  classical
  intro E q hE hpair
  let j := (grp Q z).comp (Finsupp.lmapDomain ℝ ℝ e)
  let f := (MulAut.conj z).toMonoidHom.comp ι
  have hj : Function.Injective j := (F16.Glue.geometricRepresentation_apply_injective Q.cs z).comp
    (Finsupp.mapDomain_injective hein)
  have cancel (g : Q.G) (a : Q.B →₀ ℝ) :
      vec Q (z*g*z⁻¹) (vec Q z a) = vec Q z (vec Q g a) := by
    rw [mul_assoc,vec_mul,vec_mul,vec_inv]
  have ha (g : C.G) (a : C.B →₀ ℝ) : j (vec C g a) = vec Q (f g) (j a) := by
    change vec Q z _ = vec Q (z*ι g*z⁻¹) (vec Q z _)
    rw [cancel]
    exact congrArg (vec Q z) (F49.BaseApi.transport_apply Q.cs C.cs e hM ι hi g a).symm
  have hu (a : C.B →₀ ℝ) : j (vec C v a) = vec Q u (j a) := by
    change vec Q z (Finsupp.mapDomain e (vec C v a)) = vec Q u (vec Q z _)
    rw [← hv,← vec_mul,← vec_mul,show z*(z⁻¹*u*z) = u*z by group] <;> rfl
  have hd (i : C.B) (E : Q.B →₀ ℝ) : vec Q (f (C.cs.simple i)) E - E ∈ j.range := by
    let H := vec Q z⁻¹ E
    let c := -(2 * form Q (simpleRoot (e i)) H)
    refine ⟨c • simpleRoot i,?_⟩
    change vec Q z (Finsupp.mapDomain e (c • simpleRoot i)) = vec Q (z*ι (C.cs.simple i)*z⁻¹) E - E
    rw [hi,mul_assoc,vec_mul,vec_mul]
    change vec Q z (Finsupp.mapDomain e (c • simpleRoot i)) = vec Q z (vec Q (Q.cs.simple (e i)) H) - E
    have hroot : Finsupp.mapDomain e (c • simpleRoot i) = c • simpleRoot (e i) := by
      change Finsupp.lmapDomain ℝ ℝ e (c • simpleRoot i) = _
      rw [map_smul]
      exact congrArg (c • ·) (F58.XjApi.simpleRoot_mapDomain e i).symm
    have hh : vec Q z H = E := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z E
    rw [hroot,show vec Q (Q.cs.simple (e i)) H = H - (2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i) from
      F16.Glue.geometricRepresentation_simple_apply Q.cs _ _,show vec Q z (H - (2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) =
      vec Q z H - vec Q z ((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) from map_sub _ _ _,hh]
    dsimp only [c]
    rw [neg_smul,show vec Q z (-((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i))) =
      -vec Q z ((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) from map_neg _ _]
    abel
  apply restricted_normal_form_at Q u L hnf C v j hj f ha hu hd E q hE
  have hsimple (k : C.B) : form C (simpleRoot k) q = form Q (j (simpleRoot k)) E := by
    rw [hpair]
    change _ = form Q (vec Q z (Finsupp.mapDomain e (simpleRoot k))) E
    rw [← F58.XjApi.simpleRoot_mapDomain e k]
    exact (form_move Q z⁻¹ _ _).symm.trans (by rw [inv_inv])
  intro a
  change F8.CoxeterMatrix.geometricForm C.M a q = _
  rw [F8.CH.form_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single a]
  unfold Finsupp.sum
  rw [map_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) E
  rw [hsimple,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

/-- After moving the projected transverse vector into the dominant chamber, the
new-face criterion uses its unshifted projection acted on by the white word. -/
theorem new_iff_normalized_projection
    (v w : Q.G) (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F (w*v*w⁻¹) 1 L w) :
    σ ∉ Kbefore Q F (w*v*w⁻¹) 1 L tb w ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g (vec Q (cw Q) q)) i ≤ vec Q (cw Q) q i := by
  have h := new_iff_sheet_max Q F (w*v*w⁻¹) L tb w ho hs (vec Q w q) hw hst
  have hinv : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  simpa only [mul_inv_rev,vec_mul,vec_inv,hinv] using h

/-- Translation of all points, including both points of a paired atom. -/
noncomputable def moveFace (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    Finset (AtomOf (CPFVtx Q.B)) :=
  s.image (F43.Shared.amap (act Q.cs w))

theorem act_inverse (w : Q.G) (x : CPFVtx Q.B) : act Q.cs w⁻¹ (act Q.cs w x) = x := by
  apply F58.ProjApi.cpfvtx_eq
  · rfl
  · exact vec_inv Q w x.pt

theorem moveFace_inv (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w⁻¹ (moveFace Q w s) = s := by
  classical
  have h (a : AtomOf (CPFVtx Q.B)) :
      F43.Shared.amap (act Q.cs w⁻¹) (F43.Shared.amap (act Q.cs w) a) = a := by
    cases a with
    | mk v =>
      apply congrArg AtomOf.mk
      change (v.image (act Q.cs w)).image (act Q.cs w⁻¹) = v
      simp [Finset.image_image,Function.comp_def,act_inverse]
  simp [moveFace,Finset.image_image,Function.comp_def,h]

theorem moveFace_mem (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))} (hs : s ∈ piece Q (some F) u 1) :
    moveFace Q w s ∈ piece Q (some F) (w*u*w⁻¹) 1 := by
  classical
  let X := cpf Q.cs Q.chi
  let T := pieceT Q (some F) u 1
  let T' := pieceT Q (some F) (w*u*w⁻¹) 1
  let f := act Q.cs w
  have hX := F16.cpf_isComplex Q.cs Q.chi
  have hA : IsSimpAut X f := aut_of_injective_face_map X hX f
    (fun s hs => F16.act_mem_cpf Q.cs Q.chi s hs w)
    (fun _ _ _ _ he => by simpa only [f,act_inverse] using congrArg (act Q.cs w⁻¹) he)
  have ht : Set.MapsTo T ↑(verts X) ↑(verts X) := by
    intro x hx
    rw [show T x = Fx Q.chi F (act Q.cs u x) from untwisted_T Q F u x]
    exact (F44.jvtgt Q F).1.1.mapsTo (F44.Vert.act_mem_verts Q.cs Q.chi u hx)
  have hcomm (x : CPFVtx Q.B) (hx : x ∈ verts X) : f (T x) = T' (f x) := by
    change act Q.cs w (pieceT Q (some F) u 1 x) = pieceT Q (some F) (w*u*w⁻¹) 1 (act Q.cs w x)
    rw [untwisted_T,untwisted_T,← (F44.jvtgt Q F).2.1 w _ (F44.Vert.act_mem_verts Q.cs Q.chi u hx),
      F58.TransApi.act_act,F58.TransApi.act_act,show w*u*w⁻¹*w = w*u by group]
  exact ((F43.Transport.vmap_orbitC X X T T' f hX hX ht hA.1 hA.2 hcomm).2.1 s
    (F18.JoinApi.face_subset_verts _ (piece_complex Q F u 1) s hs)).1 hs

theorem moveFace_piece (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w s ∈ piece Q (some F) (w*u*w⁻¹) 1 ↔ s ∈ piece Q (some F) u 1 := by
  refine ⟨fun hs => ?_, moveFace_mem Q F u w⟩
  have h := moveFace_mem Q F (w*u*w⁻¹) w⁻¹ hs
  simpa only [moveFace_inv,inv_inv,show w⁻¹*(w*u*w⁻¹)*w = u by group] using h

/-- Sheet membership of a translated face, with the point coordinate
transformed and root labels preserved. -/
theorem moveFace_sheet (w t : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    InSheet Q (w*t) (moveFace Q w s) ↔ InSheet Q t s := by
  classical
  constructor
  · intro h a ha x hx
    have he := h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem (act Q.cs w) hx)
    change vec Q w x.pt = vec Q (w*t) (xv Q.chi x.root) at he
    rw [vec_mul] at he
    exact F16.Glue.geometricRepresentation_apply_injective Q.cs w he
  · intro h a ha x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    change vec Q w y.pt = vec Q (w*t) (xv Q.chi y.root)
    rw [vec_mul,h c hc y hy]

theorem moveFace_block (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w s ∈ Ublk Q F (w*u*w⁻¹) 1 L w ↔
      s ∈ piece Q (some F) u 1 ∧ ∃ g : Q.G, w*g*w⁻¹ ∈ parabolic Q.cs ↑L ∧ InSheet Q g s := by
  classical
  rw [Ublk, Finset.mem_filter,moveFace_piece]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,hh,hs⟩
    refine ⟨w⁻¹*h*w,?_,(moveFace_sheet Q w _ s).1 ?_⟩
    · rwa [show w*(w⁻¹*h*w)*w⁻¹ = h by group]
    · rwa [show w*(w⁻¹*h*w) = h*w by group]
  · rintro ⟨g,hg,hs⟩
    refine ⟨w*g*w⁻¹,hg,?_⟩
    rw [show w*g*w⁻¹*w = w*g by group]
    exact (moveFace_sheet Q w g s).2 hs

theorem moveAtom_negative (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    IsNAtom Q F (F43.Shared.amap (act Q.cs w) a) ↔ IsNAtom Q F a := by
  classical
  change ((a.val.image (act Q.cs w)).Nonempty ∧ _) ↔ _
  rw [Finset.image_nonempty]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact h (act Q.cs w x) (Finset.mem_image_of_mem _ hx)
  · intro h x hx
    obtain ⟨y,hm,rfl⟩ := Finset.mem_image.mp hx
    exact h y hm

/-- The point translation used in normal form leaves all lambda labels
and their pointwise stabilizer fixed. -/
theorem moveFace_label_fixer (w g : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    (∀ a ∈ moveFace Q w s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) ↔
       ∀ a ∈ s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root := by
  classical
  constructor
  · intro h a ha x hx
    exact h _ (Finset.mem_image_of_mem _ ha) (act Q.cs w x) (Finset.mem_image_of_mem (act Q.cs w) hx)
  · intro h d hd x hx
    obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact h a hm y hy

/-- A normalized new face is characterized entirely by the raw face,
the stabilizer of its sheet, and its projected frame vector. -/
theorem moveFace_new (w : Q.G) (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w s ∈ Ublk Q F (w*u*w⁻¹) 1 L w \ Oblk Q F (w*u*w⁻¹) 1 L tb w ↔
      (s ∈ piece Q (some F) u 1 ∧ ∃ g : Q.G, vec Q g q = q ∧ InSheet Q g s) ∧
      ∀ g : Q.G, (∀ a ∈ s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g (vec Q (cw Q) q)) i ≤ vec Q (cw Q) q i := by
  classical
  have hstab (g : Q.G) : w*g*w⁻¹ ∈ parabolic Q.cs ↑L ↔ vec Q g q = q := by
    rw [← hst,← fixed_conj]
    rw [show w⁻¹*(w*g*w⁻¹)*w = g by group]
  have hmem := moveFace_block Q F u L w s
  simp only [hstab] at hmem
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hs,ho'⟩
    refine ⟨hmem.1 hs,?_⟩
    have hnew : moveFace Q w s ∉ Kbefore Q F (w*u*w⁻¹) 1 L tb w :=
      fun h => ho' (Finset.mem_filter.mpr ⟨hs,h⟩)
    exact fun g hg => (new_iff_normalized_projection Q F L tb u w q hw hst ho hs).1 hnew g
      ((moveFace_label_fixer Q w g s).2 hg)
  · rintro ⟨h₁,h₂⟩
    have hs := hmem.2 h₁
    refine ⟨hs,fun h => ?_⟩
    apply (new_iff_normalized_projection Q F L tb u w q hw hst ho hs).2 _ ((Finset.mem_filter.mp h).2)
    exact fun g hg => h₂ g ((moveFace_label_fixer Q w g s).1 hg)

/-- To check that the normalized component block contains no negative atom,
it suffices to check singleton faces on the raw identity sheet. -/
theorem normalized_nfree_of_sheet (w : Q.G) (hnf : IsNF Q L (w*u*w⁻¹) 1)
    (h : ∀ a : AtomOf (CPFVtx Q.B), {a} ∈ piece Q (some F) u 1 →
      InSheet Q 1 {a} → ¬ IsNAtom Q F a) :
    Ablk Q F (w*u*w⁻¹) 1 L w = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  let v := w*u*w⁻¹
  let A := Ablk Q F v 1 L w
  have hh := negative_face Q F v L w hnf
  have hsub : {a} ⊆ A := Finset.singleton_subset_iff.mpr ha
  have hs := (piece_complex Q F v 1).2 A hh {a} hsub
  have hA := common_sheet_of_fixed_N Q F v L w hnf
    (fixed_N_of_vertex_formula Q F v L w (N_point Q F v L w))
  have ht : InSheet Q w {a} := fun t hm => hA t (hsub hm)
  let a' := F43.Shared.amap (act Q.cs w⁻¹) a
  have hm : moveFace Q w⁻¹ {a} = {a'} := Finset.image_singleton _ _
  have hp := moveFace_mem Q F v w⁻¹ hs
  rw [hm,inv_inv,show w⁻¹*v*w = u by dsimp [v]; group] at hp
  have hs' := (moveFace_sheet Q w⁻¹ w {a}).2 ht
  rw [hm,inv_mul_cancel] at hs'
  exact h a' hp hs' ((moveAtom_negative Q F w⁻¹ a).2 (Finset.mem_filter.mp ha).2)

theorem nodup_sum {α R : Type} [DecidableEq α] [AddCommMonoid R] (f : α → R) (l : List α)
    (hl : l.Nodup) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    have ha : a ∉ l.toFinset := by simpa using hn
    simp [ih ht,ha]

/-- The product of a colour class is the simple word in any enumeration
of its vertices. -/
theorem colour_word_list {D G : Type} [Fintype D] [Group G] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N G) (χ : Bicolouring cs) (c : Bool) (l : List D) (hnd : l.Nodup)
    (hmem : ∀ i, i ∈ l ↔ χ.colour i = c) :
    χ.prod c = (l.map cs.simple).prod := by
  classical
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro x
  have he : l.toFinset = Finset.univ.filter (fun i => χ.colour i = c) := by
    ext i
    simpa using hmem i
  rw [F49.BaseApi.prod_apply16 cs χ c x,
    F58.BaseApi.list_apply cs χ c l hnd (fun i hi => (hmem i).1 hi) x,nodup_sum _ _ hnd,he]

/-- The parent white word splits as the missing-white twist and the image
of the full complementary parabolic's white word. -/
theorem parabolic_white_word {D G : Type} [Fintype D] [Group G] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N G) (χ : Bicolouring cs) (e : D → Q.B) (he : Function.Injective e)
    (I : Finset Q.B) (c : Bool) (hi : ∀ i ∈ I, Q.chi.colour i = c)
    (hr : ∀ i, i ∉ I ↔ ∃ j, e j = i) (hc : ∀ j, χ.colour j = Q.chi.colour (e j))
    (ι : G →* Q.G) (hι : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    cw Q = (if c then 1 else (I.toList.map Q.cs.simple).prod) * ι (χ.prod false) := by
  classical
  let p : List Q.B := if c then [] else I.toList
  let t := (Finset.univ.filter (fun j => χ.colour j = false)).toList
  have hpm (i : Q.B) : i ∈ p ↔ i ∈ I ∧ c = false := by
    cases c <;> simp [p]
  have htm (j : D) : j ∈ t ↔ χ.colour j = false := by simp [t]
  have hpn : p.Nodup := by cases c <;> simp [p,Finset.nodup_toList]
  have htn : t.Nodup := Finset.nodup_toList _
  have dis (i : Q.B) (hp : i ∈ p) : i ∉ t.map e := by
    rintro hit
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hit
    exact (hr i).2 ⟨j,hji⟩ ((hpm i).1 hp).1
  have hnd : (p ++ t.map e).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨hpn,htn.map he,fun a ha b hb hab => dis a ha (hab ▸ hb)⟩
  have hmem (i : Q.B) : i ∈ p ++ t.map e ↔ Q.chi.colour i = false := by
    rw [List.mem_append]
    constructor
    · rintro (hp|ht)
      · obtain ⟨hm,hh⟩ := (hpm i).1 hp
        exact (hi i hm).trans hh
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        exact (hc j).symm.trans ((htm j).1 hj)
    · intro hw
      by_cases hI : i ∈ I
      · exact Or.inl ((hpm i).2 ⟨hI,(hi i hI).symm.trans hw⟩)
      · obtain ⟨j,rfl⟩ := (hr i).1 hI
        exact Or.inr (List.mem_map.mpr ⟨j,(htm j).2 ((hc j).trans hw),rfl⟩)
  have hpre : (p.map Q.cs.simple).prod = if c then 1 else (I.toList.map Q.cs.simple).prod := by
    cases c <;> simp [p]
  change Q.chi.prod false = _
  rw [colour_word_list Q.cs Q.chi false _ hnd hmem,colour_word_list cs χ false t htn htm,
    List.map_append,List.prod_append,hpre]
  congr 1
  simp only [map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun i _ => (hι i).symm))

/-- Passing from the sheet vector to the frame vector adds the child white
word. The two frames differ by the product of all child white words. -/
theorem component_frame_pairing (C : CoxFactor) (e : C.B → Q.B) (s t : Q.G)
    (E : Q.B →₀ ℝ) (q : C.B →₀ ℝ)
    (hy : ∀ k, form C (simpleRoot k) q = form Q (simpleRoot (e k)) (vec Q s⁻¹ E))
    (hword : ∀ a, vec Q (s⁻¹*t) (Finsupp.mapDomain e a) = Finsupp.mapDomain e (vec C (cw C) a)) :
    ∀ k, form C (simpleRoot k) (vec C (cw C) q) = form Q (simpleRoot (e k)) (vec Q t⁻¹ E) := by
  classical
  let j := Finsupp.lmapDomain ℝ ℝ e
  have hy' (a : C.B →₀ ℝ) : form C a q = form Q (j a) (vec Q s⁻¹ E) := by
    change F8.CoxeterMatrix.geometricForm C.M a q = _
    rw [F8.CH.form_eq_sum]
    conv_rhs => rw [← Finsupp.sum_single a]
    unfold Finsupp.sum
    rw [map_sum,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) _
    rw [hy,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change _ = _ * form Q (Finsupp.mapDomain e (simpleRoot k)) _
    rw [← F58.XjApi.simpleRoot_mapDomain]
  intro k
  have hc : (cw C)⁻¹ = cw C := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self C.cs C.chi false)
  have hh := form_move C (cw C) (simpleRoot k) q
  rw [hc] at hh
  rw [← hh,hy']
  change form Q (Finsupp.mapDomain e (vec C (cw C) (simpleRoot k))) _ = _
  have hm := form_move Q (t⁻¹*s) (simpleRoot (e k)) (vec Q s⁻¹ E)
  rw [mul_inv_rev,inv_inv] at hm
  rw [← hword,← F58.XjApi.simpleRoot_mapDomain,hm,← vec_mul,show t⁻¹*s*s⁻¹ = t⁻¹ by group]

open Classical in
/-- Raw component block before moving its transverse vector into the dominant chamber. -/
noncomputable def rawBlockAt (q : Q.B →₀ ℝ) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u 1).filter (fun s => ∃ g : Q.G, vec Q g q = q ∧ InSheet Q g s)

/-- The pointwise stabilizer of the face labels makes the framed vector coordinatewise maximal. -/
def maximalLabels (q : Q.B →₀ ℝ) (s : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ g : Q.G, (∀ a ∈ s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
    ∀ i, (vec Q g q) i ≤ q i

open Classical in
noncomputable def rawOldAt (q : Q.B →₀ ℝ) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (rawBlockAt Q F u q).filter (fun s => ¬ maximalLabels Q (vec Q (cw Q)⁻¹ q) s)

theorem moveAtom_inv (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    F43.Shared.amap (act Q.cs w⁻¹) (F43.Shared.amap (act Q.cs w) a) = a := by
  have hh := moveFace_inv Q w {a}
  simpa only [moveFace,Finset.image_singleton,Finset.singleton_inj] using hh

theorem moveAtom_verts (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    a ∈ verts (piece Q (some F) u 1) ↔
      F43.Shared.amap (act Q.cs w) a ∈ verts (piece Q (some F) (w*u*w⁻¹) 1) := by
  change a ∈ F11.verts _ ↔ _ ∈ F11.verts _
  rw [F11.Iso.mem_verts,F11.Iso.mem_verts]
  simpa only [moveFace,Finset.image_singleton] using (moveFace_piece Q F u w {a}).symm

theorem raw_pair_new (w : Q.G) (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) (s : Finset (AtomOf (CPFVtx Q.B))) :
    s ∈ rawBlockAt Q F u q \ rawOldAt Q F u q ↔
      moveFace Q w s ∈ Ublk Q F (w*u*w⁻¹) 1 L w \ Oblk Q F (w*u*w⁻¹) 1 L tb w := by
  classical
  rw [moveFace_new Q F u L tb w q hw hst ho s]
  have hinv : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  have hb : s ∈ rawBlockAt Q F u q ↔ s ∈ piece Q (some F) u 1 ∧ ∃ g, vec Q g q = q ∧ InSheet Q g s :=
    Finset.mem_filter
  have hold : s ∈ rawOldAt Q F u q ↔ s ∈ rawBlockAt Q F u q ∧ ¬ maximalLabels Q (vec Q (cw Q) q) s := by
    simp only [rawOldAt, Finset.mem_filter, hinv]
  change _ ↔ _ ∧ maximalLabels Q (vec Q (cw Q) q) s
  rw [Finset.mem_sdiff,hold,←hb]
  exact ⟨fun ⟨hb,hn⟩ => ⟨hb,Classical.byContradiction (fun h => hn ⟨hb,h⟩)⟩,
    fun ⟨hb,hm⟩ => ⟨hb,fun h => h.2 hm⟩⟩

/-- Simultaneous dimension and relative homology transport, for each
block order on the normalized component. -/
theorem raw_pair_transport (w : Q.G) (q : Q.B →₀ ℝ)
    (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) :
    dim (piece Q (some F) u 1) = dim (piece Q (some F) (w*u*w⁻¹) 1) ∧
    ∀ i, Nonempty (relHomology (rawBlockAt Q F u q) (rawOldAt Q F u q) i ≃ₗ[ℤ]
      relHomology (Ublk Q F (w*u*w⁻¹) 1 L w) (Oblk Q F (w*u*w⁻¹) 1 L tb w) i) := by
  classical
  let X := piece Q (some F) u 1
  let Y := piece Q (some F) (w*u*w⁻¹) 1
  let f := F43.Shared.amap (act Q.cs w)
  let v := w*u*w⁻¹
  let f' := F43.Shared.amap (act Q.cs w⁻¹)
  have hm (a) : a ∈ verts X ↔ f a ∈ verts Y := moveAtom_verts Q F u w a
  have hleft (a) : f' (f a) = a := moveAtom_inv Q w a
  have hright (a) : f (f' a) = a := by simpa only [inv_inv] using moveAtom_inv Q w⁻¹ a
  let e : verts X ≃ verts Y :=
    { toFun := fun a => ⟨f a.val,(hm a.val).1 a.property⟩
      invFun := fun a => ⟨f' a.val,(hm _).2 (by rw [hright]; exact a.property)⟩
      left_inv := fun a => Subtype.ext (hleft a.val)
      right_inv := fun a => Subtype.ext (hright a.val) }
  have hbij : Set.BijOn f (↑(verts X)) (↑(verts Y)) :=
    ⟨fun a h => (hm a).1 h,fun _ _ _ _ h => by simpa only [hleft] using congrArg f' h,
      fun a h => ⟨f' a,(hm _).2 (by rwa [hright]),hright a⟩⟩
  have hIso := F43.Shared.simpIso_of_vmap X Y (piece_complex Q F u 1) (piece_complex Q F v 1) f hbij
    (fun s _ => (moveFace_piece Q F u w s).symm)
  have hd := (F11.simpIso_homIso X Y hIso).1
  refine ⟨hd,?_⟩
  intro i
  have heq (t : Finset (verts X)) :
      (t.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
        moveFace Q w (t.map (Function.Embedding.subtype (· ∈ verts X))) := by
    simp only [Finset.map_eq_image,moveFace,Finset.image_image]
    rfl
  have hpair := relative_homIso (U := rawBlockAt Q F u q) (O := rawOldAt Q F u q)
    (P := Ublk Q F v 1 L w) (D := Oblk Q F v 1 L tb w) e
    (fun s hs => F18.JoinApi.face_subset_verts X (piece_complex Q F u 1) s (Finset.mem_filter.mp hs).1)
    (fun s hs => F18.JoinApi.face_subset_verts Y (piece_complex Q F v 1) s (Finset.mem_filter.mp hs).1)
    (fun t => by rw [heq]; exact raw_pair_new Q F u L tb w q hw hst ho _) i
  exact hpair

end ComponentProofs

section Assembly

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (e : D → Q.B) (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
  (hM : ∀ i j, N i j = Q.M (e i) (e j)) (hcol : ∀ k, χ.colour k = Q.chi.colour (e k))
  (ι : G →* Q.G) (hi : ∀ k, ι (cs.simple k) = Q.cs.simple (e k))

theorem nestedDomains {B C D : Type} (f : B → C) (g : C → D) (x : B →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f x) = Finsupp.mapDomain (g ∘ f) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add,ha,hb]
  | single i c => simp

theorem preimageFace {V W : Type} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hY : IsComplex Y) (f : V → W) (hb : Set.BijOn f (↑(verts X)) (↑(verts Y)))
    (hf : ∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y) {t : Finset W} (ht : t ∈ Y) :
    ∃ s ∈ X, s.image f = t := by
  classical
  let s := (verts X).filter (fun a => f a ∈ t)
  have hall : s ⊆ verts X := Finset.filter_subset _ _
  have hh : s.image f = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ha).2
    · intro hy
      obtain ⟨a,ha,rfl⟩ := hb.surjOn (F18.JoinApi.face_subset_verts _ hY t ht hy)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hy⟩)
  exact ⟨s,(hf s hall).2 (by rwa [hh]),hh⟩

include he hr hM hcol hi in
theorem chart_face_roots (hnf : IsNF Q L u 1)
    (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) (τ : Finset (AtomOf (CPFVtx Q.B)))
    (ht : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b))
    (hm : τ.image (F43.Shared.amap (linkCoord Q F u L b e)) = (familyPack as).image (chartMap P)) (r : Q.B →₀ ℝ) :
    r ∈ faceRoots τ ↔ ∃ j, ∃ a ∈ faceRoots (as j), Finsupp.mapDomain (e ∘ P.e j) a = r := by
  classical
  have hsheet := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have H := parabolic_link_sheets Q F u L b cs χ e he hr hM hcol ι hi b hsheet
  rw [negative_link Q F u L b hnf] at ht
  have hX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u (negative_face Q F u L b hnf))
  rw [amap_roots (linkCoord Q F u L b e) e τ
    (fun a ha x hx => H.2.2.1 x (orbit_atom_raw_vertex hX ht ha hx)) r,hm]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨j,a,ha,rfl⟩ := (chart_roots P as q).1 hq
    exact ⟨j,a,ha,(nestedDomains _ _ _).symm⟩
  · rintro ⟨j,a,ha,rfl⟩
    exact ⟨_,(chart_roots P as _).2 ⟨j,a,ha,rfl⟩,nestedDomains _ _ _⟩

include hP he hr hM hcol hi in
theorem identity_fiber_nfree (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (vs : ∀ j, (P.Q j).G)
    (hmap : let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
      let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
      let f := F43.Shared.amap (linkCoord Q F u L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y)) :
    ∀ j, ∀ a : AtomOf (CPFVtx (P.Q j).B), {a} ∈ piece (P.Q j) (some F) (vs j) 1 →
      InSheet (P.Q j) 1 {a} → ¬ IsNAtom (P.Q j) F a := by
  classical
  intro j a ha hsheet hN
  let K := fun j => piece (P.Q j) (some F) (vs j) 1
  let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
  let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
  let f := F43.Shared.amap (linkCoord Q F u L b e)
  let p : Σₗ j, AtomOf (CPFVtx (P.Q j).B) := toLex ⟨j,a⟩
  have hp : p ∈ verts (joinF K) := (F18.mem_verts_joinF K (fun j => piece_complex _ F _ 1) j a).2
    ((F11.Iso.mem_verts _ _).2 ha)
  have HY := joint_chart F P hP vs
  obtain ⟨d,hd,hfd⟩ := hmap.1.surjOn (HY.1.mapsTo hp)
  have hdx : {d} ∈ X := (F11.Iso.mem_verts _ _).1 hd
  have hraw : rawSheet cs χ (1 : G) (Finset.image f {d}) := by
    rw [Finset.image_singleton,show f d = chartMap P p from hfd]
    intro c hc y hy
    rw [Finset.mem_singleton] at hc
    subst c
    obtain ⟨x,hx,rfl⟩ := (chartMap_mem P j a _).1 hy
    change Finsupp.mapDomain _ x.pt = _
    have hx₁ := hsheet a (Finset.mem_singleton_self _) x hx
    change x.pt = vec (P.Q j) 1 _ at hx₁
    simpa only [vec,grp,F16.Glue.geometricRepresentation_one_apply,F49.ProdApiAuxBlock.xv_block hP] using
      congrArg (Finsupp.mapDomain (P.e j)) hx₁
  have hdM := (mem_M_time Q F u L tb b cs χ e he hr hM hcol ι hi hnf ho hdx).2
    ⟨1,by simp [sheetIndex],hraw⟩
  apply (Finset.mem_filter.mp hdM).2 d (Finset.mem_singleton_self _)
  have hcf := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have HH := parabolic_link_sheets Q F u L b cs χ e he hr hM hcol ι hi b hcf
  have hlink : {d} ∈ orbitC (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b))) (pieceT Q (some F) u 1) := by
    rwa [← negative_link Q F u L b hnf]
  have hXX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u (negative_face Q F u L b hnf))
  have hne := (F16.atoms_spec _ _ _ (F18.PieceFix.mem_atoms_of_mem_orbitC _ _ {d} hlink d (by simp))).2.1
  refine ⟨hne,fun x hx => ?_⟩
  let φ := linkCoord Q F u L b e
  have hroot : Finsupp.mapDomain e (φ x).root = x.root :=
    HH.2.2.1 x (orbit_atom_raw_vertex hXX hlink (Finset.mem_singleton_self d) hx)
  have him : φ x ∈ (f d).val := Finset.mem_image_of_mem _ hx
  rw [show f d = chartMap P p from hfd] at him
  obtain ⟨y,hy,hinc⟩ := (chartMap_mem P j a _).1 him
  have hfull : Finsupp.mapDomain (e ∘ P.e j) y.root = x.root :=
    (nestedDomains _ _ _).symm.trans ((congrArg (Finsupp.mapDomain e) (congrArg CPFVtx.root hinc)).trans hroot)
  rw [← hfull]
  exact (negLabel_embed Q F (P.Q j) (e ∘ P.e j) (he.comp (hP.e_inj j))
    (fun i => (hP.col j i).trans (hcol _)) y.root).2 (hN.2 y hy)

include hP he hM hi in
theorem time_equal_iff (ho : IsBlockOrder Q L tb) (E : Q.B →₀ ℝ)
    (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j)) (t : ∀ j, (P.Q j).G) :
    tb (sheetIndex Q F u L b ι (pelt P t)) = tb b ↔ ∀ j, vec (P.Q j) (t j) (y j) = y j := by
  let s := b*twistWord Q F u L b
  let g := ι (pelt P t)
  have heq : sheetIndex Q F u L b ι (pelt P t) * b⁻¹ = s*g*s⁻¹ := by unfold sheetIndex; dsimp [s,g]; group
  rw [eq_comm,ho.1,heq,← hE]
  rw [show s*g*s⁻¹ = (s⁻¹)⁻¹*g*s⁻¹ by rw [inv_inv],fixed_conj]
  exact product_fixes_iff Q P hP e he hM ι hi (vec Q s⁻¹ E) y hy t

theorem mem_raw_new (C : CoxFactor) (F' : F16.Refl) (v : C.G) (q : C.B →₀ ℝ)
    (a : Finset (AtomOf (CPFVtx C.B))) :
    a ∈ rawBlockAt C F' v q \ rawOldAt C F' v q ↔
      a ∈ rawBlockAt C F' v q ∧ maximalFor C (vec C (cw C)⁻¹ q) (faceRoots a) := by
  classical
  have he : maximalLabels C (vec C (cw C)⁻¹ q) a ↔ maximalFor C (vec C (cw C)⁻¹ q) (faceRoots a) :=
    forall_congr' (fun g => imp_congr_left (fixes_faceRoots C g a).symm)
  simp only [Finset.mem_sdiff,rawOldAt,Finset.mem_filter,he]
  tauto

include hP he hr hM hcol hi in
theorem chart_new_iff (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (hι : ι.range = parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ) (hsur : Function.Surjective (pelt P))
    (E : Q.B →₀ ℝ) (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j))
    (hframe : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)))
    (vs : ∀ j, (P.Q j).G) (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B)))
    (has : ∀ j, as j ∈ piece (P.Q j) (some F) (vs j) 1)
    (τ : Finset (AtomOf (CPFVtx Q.B))) (ht : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b))
    (hm : τ.image (F43.Shared.amap (linkCoord Q F u L b e)) = (familyPack as).image (chartMap P)) :
    τ ∈ Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b ↔
      ∀ j, as j ∈ rawBlockAt (P.Q j) F (vs j) (y j) \ rawOldAt (P.Q j) F (vs j) (y j) := by
  classical
  have hB : τ ∈ Mblk Q F u 1 L b ↔ ∀ j, as j ∈ rawBlockAt (P.Q j) F (vs j) (y j) := by
    rw [mem_M_time Q F u L tb b cs χ e he hr hM hcol ι hi hnf ho ht,hm]
    constructor
    · rintro ⟨g,hg,hs⟩
      obtain ⟨t,rfl⟩ := hsur g
      have H := (time_equal_iff Q F u L tb b P hP e he hM ι hi ho E hE y hy t).1 hg
      have T := (chart_sheet_iff P hP t as).1 hs
      exact fun j => Finset.mem_filter.mpr ⟨has j,t j,H j,T j⟩
    · intro H
      have h (j) := (Finset.mem_filter.mp (H j)).2
      choose t htf hts using h
      exact ⟨pelt P t,(time_equal_iff Q F u L tb b P hP e he hM ι hi ho E hE y hy t).2 htf,
        (chart_sheet_iff P hP t as).2 hts⟩
  have hN (hU : τ ∈ Mblk Q F u 1 L b) : τ ∉ Mpblk Q F u 1 L tb b ↔
      ∀ j, maximalFor (P.Q j) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) (faceRoots (as j)) := by
    let A := Ablk Q F u 1 L b
    have hu := adjoin_negative Q F u L b hnf (Finset.mem_filter.mp hU).1
    have hr' := chart_face_roots Q F u L b P e he hr hM hcol ι hi hnf as τ ht hm
    have hn : τ ∉ Mpblk Q F u 1 L tb b ↔ A ∪ τ ∉ Kbefore Q F u 1 L tb b := by
      change ¬τ ∈ (Mblk Q F u 1 L b).filter _ ↔ _
      rw [Finset.mem_filter,and_iff_right hU]
    rw [hn,new_iff_maximalFor Q F u L tb b ho hu E hdom hE]
    exact product_face_max Q F u L b P hP e he hM ι hi hcol hι hsur _ _ hframe τ (fun j => faceRoots (as j)) hr'
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hU,hn⟩ j
    exact (mem_raw_new _ _ _ _ _).2 ⟨hB.1 hU j,(hN hU).1 hn j⟩
  · intro H
    have hb := hB.2 (fun j => ((mem_raw_new _ _ _ _ _).1 (H j)).1)
    exact ⟨hb,(hN hb).2 (fun j => ((mem_raw_new _ _ _ _ _).1 (H j)).2)⟩

include hP he hr hM hcol hi in
theorem component_data (hnf : IsNF Q L u 1) (vs : ∀ j, (P.Q j).G)
    (hv : b⁻¹*u*b = twistWord Q F u L b * ι (pelt P vs) * (twistWord Q F u L b)⁻¹)
    (E : Q.B →₀ ℝ) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    ∃ y : ∀ j, (P.Q j).B →₀ ℝ,
      (∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
        form (P.Q j) (simpleRoot i) (y j)) ∧
      (∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
        form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j))) ∧
      ∀ j, ∃ w : (P.Q j).G, ∃ S : Finset (P.Q j).B, IsNF (P.Q j) S (w*vs j*w⁻¹) 1 ∧
        vec (P.Q j) w (y j) ∈ F8.closedChamber (P.Q j).M ∧
        ∀ g, vec (P.Q j) g (vec (P.Q j) w (y j)) = vec (P.Q j) w (y j) ↔ g ∈ parabolic (P.Q j).cs ↑S := by
  classical
  let k := twistWord Q F u L b
  let s := b*k
  let embed (j : Fin P.r) := e ∘ P.e j
  let incl (j : Fin P.r) := ι.comp (P.iota j)
  have hm (j : Fin P.r) (a d : (P.Q j).B) : (P.Q j).M a d = Q.M (embed j a) (embed j d) :=
    (hP.mat j a d).trans (hM _ _)
  have hgen (j : Fin P.r) (a : (P.Q j).B) :
      incl j ((P.Q j).cs.simple a) = Q.cs.simple (embed j a) := by
    change ι (P.iota j _) = _
    rw [hP.gen,hi]; rfl
  have hvec (j : Fin P.r) : ∃ y : (P.Q j).B →₀ ℝ, ∀ i, form (P.Q j) (simpleRoot i) y =
      form Q (simpleRoot (embed j i)) (vec Q s⁻¹ E) := by
    obtain ⟨y,hy⟩ := restricted_vector Q (P.Q j) (Finsupp.lmapDomain ℝ ℝ (embed j)) (vec Q s⁻¹ E)
    refine ⟨y,fun i => ?_⟩
    exact (hy _).trans (congrArg (fun r => form Q r (vec Q s⁻¹ E)) (F58.XjApi.simpleRoot_mapDomain (embed j) i).symm)
  choose y hy using hvec
  have hD : s⁻¹*u*s = ι (pelt P vs) := by
    calc s⁻¹*u*s = k⁻¹*(b⁻¹*u*b)*k := by dsimp [s]; group
         _ = _ := by rw [hv]; change k⁻¹*(k*_*k⁻¹)*k = _; group
  have hword : cw Q = k*ι (χ.prod false) := parabolic_white_word Q cs χ e he _ _
    (fun i h => negative_colour Q F u L b (i := i) h) hr hcol ι hi
  have hw : s⁻¹*(b*cw Q) = ι (χ.prod false) := by rw [hword]; dsimp [s]; group
  have act (j : Fin P.r) (g : G) (g' : (P.Q j).G)
      (h : ∀ r : (P.Q j).B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain (P.e j) r) =
        Finsupp.mapDomain (P.e j) (vec (P.Q j) g' r)) (r : (P.Q j).B →₀ ℝ) :
      vec Q (ι g) (Finsupp.mapDomain (embed j) r) = Finsupp.mapDomain (embed j) (vec (P.Q j) g' r) := by
    change vec Q (ι g) (Finsupp.mapDomain (e ∘ P.e j) r) = Finsupp.mapDomain (e ∘ P.e j) _
    rw [← nestedDomains,← nestedDomains]
    exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi g _).trans (congrArg (Finsupp.mapDomain e) (h _))
  refine ⟨y,fun j i => (hy j i).symm,?_,?_⟩
  · intro j i
    have hcwinv : (cw (P.Q j))⁻¹ = cw (P.Q j) := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self _ _ false)
    rw [hcwinv]
    symm
    apply component_frame_pairing Q (P.Q j) (embed j) s (b*cw Q) E (y j) (hy j) _ i
    intro r
    rw [hw]
    exact act j _ _ (F49.ProdApiAuxBlock.prod_block hP j false) r
  · intro j
    have ha (r : (P.Q j).B →₀ ℝ) : vec Q (s⁻¹*u*s) (Finsupp.mapDomain (embed j) r) =
        Finsupp.mapDomain (embed j) (vec (P.Q j) (vs j) r) := by
      rw [hD]
      exact act j _ _ (F49.ProdApiAuxBlock.pelt_act hP vs j) r
    obtain ⟨w,S,hdom,hn,hs,_⟩ := parabolic_component_nf_at Q u L hnf (P.Q j) (embed j)
      (he.comp (hP.e_inj j)) (hm j) (incl j) (hgen j) s (vs j) ha E (y j) hE (hy j)
    exact ⟨w,S,hn,hdom,hs⟩

end Assembly

namespace Extreme

open U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

theorem cone_vanish {V : Type} [LinearOrder V] (S : Finset V) (X : Finset (Finset V)) (hX : IsComplex X)
    (hS : ∀ s∈X, s ⊆ S) (p : S) (hins : ∀ s∈X, insert p.val s ∈ X) : U04Aux.Acyclic X := by
  classical
  letI : DecidableEq (↥S) := LinearOrder.toDecidableEq
  let D := U04Aux.restrictFaces S X
  let a := Function.Embedding.subtype (fun x => x ∈ S)
  have hm (s : Finset S) : s ∈ D ↔ s.map a ∈ X := U04Aux.mem_restrictFaces hS s
  have hD : IsComplex D :=
    ⟨(hm ∅).2 (by simpa using hX.1),fun s hs t ht => (hm t).2 (hX.2 _ ((hm s).1 hs) _ (Finset.map_subset_map.mpr ht))⟩
  have hi (s : Finset S) (hs : s∈D) : insert p s ∈ D := by
    apply (hm _).2
    rw [Finset.map_insert]
    exact hins _ ((hm _).1 hs)
  let O := D.filter (fun s => p ∉ s)
  have ho : IsComplex O := ⟨Finset.mem_filter.mpr ⟨hD.1,Finset.notMem_empty _⟩,
    fun s hs t ht => Finset.mem_filter.mpr ⟨hD.2 _ (Finset.mem_filter.mp hs).1 _ ht,
      fun hp => (Finset.mem_filter.mp hs).2 (ht hp)⟩⟩
  have he : D = U04Aux.coneFaces p O := by
    ext s
    rw [U04Aux.cone_mem,Finset.mem_filter]
    refine ⟨fun h => ⟨hD.2 _ h _ (Finset.erase_subset _ _),Finset.notMem_erase _ _⟩,fun h => ?_⟩
    by_cases hp : p ∈ s
    · simpa only [Finset.insert_erase hp] using hi _ h.1
    · simpa only [Finset.erase_eq_of_notMem hp] using h.1
  have hvan : U04Aux.Acyclic D := by
    rw [he]
    exact U04Aux.cone_acyclic p O ho (fun s hs => (Finset.mem_filter.mp hs).2)
  have e := F11.Iso.homIso_push (OrderEmbedding.subtype (fun v => v ∈ S)) (U04Aux.restrictFaces S X)
  rw [U04Aux.push_restrictFaces hS] at e
  intro i
  haveI := hvan i
  exact (Classical.choice (e.2 i)).injective.subsingleton

theorem face_range_vanish {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (i : ℤ)
    (hgap : ∀ s∈Y, (s.card : ℤ) ≠ i+1) : Subsingleton (homology Y i) := by
  haveI : IsEmpty (faces Y i) := ⟨fun ⟨s,hs⟩ => (hgap _ (Finset.mem_filter.mp hs).1) (Finset.mem_filter.mp hs).2⟩
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

/-- The new faces of a shelling interval have vanishing augmented homology below the size of its maximal simplex minus one. -/
theorem interval_lower {V : Type} [LinearOrder V] (I A : Finset V) (Y : Finset (Finset V))
    (hY : ∀ s, s ∈ Y ↔ I ⊆ s ∧ s ⊆ A) (i : ℤ) (hi : A ⊆ I → i < (A.card:ℤ)-1) : Subsingleton (homology Y i) := by
  classical
  have hX : IsComplex A.powerset :=
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),fun s hs t ht => Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))⟩
  by_cases htop : A ⊆ I
  · apply face_range_vanish
    intro s hs hcard
    have he := Finset.Subset.antisymm ((hY s).1 hs).2 (htop.trans ((hY s).1 hs).1)
    rw [he] at hcard
    have := hi htop
    omega
  obtain ⟨p,hpA,hpI⟩ := Finset.not_subset.mp htop
  have hv := cone_vanish A A.powerset hX (fun s hs => Finset.mem_powerset.mp hs) ⟨p,hpA⟩
    (fun s hs => Finset.mem_powerset.mpr (Finset.insert_subset hpA (Finset.mem_powerset.mp hs)))
  by_cases hI : I=∅
  · have he : Y=A.powerset := by ext s; rw [hY,Finset.mem_powerset,hI]; simp
    rw [he]
    exact hv i
  let O := A.powerset.filter (fun s => ¬ I ⊆ s)
  have hO : IsComplex O := by
    refine ⟨Finset.mem_filter.mpr ⟨hX.1,fun h => hI (Finset.Subset.antisymm h (Finset.empty_subset _))⟩,?_⟩
    intro s hs t ht
    exact Finset.mem_filter.mpr ⟨hX.2 _ (Finset.mem_filter.mp hs).1 _ ht,
      fun h => (Finset.mem_filter.mp hs).2 (h.trans ht)⟩
  have hvO := cone_vanish A O hO (fun s hs => Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) ⟨p,hpA⟩ (by
    intro s hs
    obtain ⟨hsub,hmiss⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hpA (Finset.mem_powerset.mp hsub)),?_⟩
    intro h
    apply hmiss
    intro q hq
    rcases Finset.mem_insert.mp (h hq) with he | hs
    · exact False.elim (hpI (by simpa only [he] using hq))
    · exact hs)
  have he : Y=A.powerset \ O := by
    ext s
    rw [hY]
    simp only [O,Finset.mem_sdiff,Finset.mem_powerset,Finset.mem_filter]
    tauto
  rw [he]
  exact (U04Aux.rel_vanish_acyclic hX hO (Finset.filter_subset _ _) hvO i).1 (hv i)

/-- Successive lower-vanishing relative steps imply lower vanishing of their union, including a void initial filtration stage. -/
theorem filtration_lower {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (d : ℤ)
    (S : ℕ → Finset (Finset V)) (n : ℕ) (hfinal : S n = Δ) (hzero : S 0=∅)
    (hcx : ∀ k, S k = ∅ ∨ IsComplex (S k)) (hle : ∀ k, S k ⊆ S (k+1))
    (hstep : ∀ k < n, ∀ i < d, Subsingleton (homology (S (k+1) \ S k) i))
    (i : ℤ) (hi : i < d) : Subsingleton (homology Δ i) := by
  classical
  suffices h : ∀ k ≤ n, Subsingleton (homology (S k) i) by rw [← hfinal]; exact h n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    rw [hzero]
    exact face_range_vanish _ i (fun _ h => (Finset.notMem_empty _ h).elim)
  | succ k ih =>
    intro hk
    rcases hcx k with h0 | hc
    · simpa only [h0,Finset.sdiff_empty] using hstep k (by omega) i hi
    rcases hcx (k+1) with h0 | hc'
    · rw [h0]
      exact face_range_vanish _ i (fun _ h => (Finset.notMem_empty _ h).elim)
    haveI := ih (by omega)
    haveI : Subsingleton (F6.relHomology (S (k+1)) (S k) i) := hstep k (by omega) i hi
    apply (F6.vanish_iff_conn _ _ hc hc' (hle k) i).2
    exact ⟨fun x => ⟨0,Subsingleton.elim _ _⟩,fun x y _ => Subsingleton.elim x y⟩

namespace HalfTurn

theorem even_word {G : Type*} [Group G] (x y : G) (m : ℕ) :
    F9.altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero => simp [F9.altProd]
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ']
    change x * (y * F9.altProd x y (2 * m)) = x * y * (x * y) ^ m
    rw [ih, mul_assoc]

theorem longest_action_of_simples (Q : CoxFactor) (δ : Equiv.Perm Q.B) (w : Q.G)
    (hh : ∀ i, grp Q w (simpleRoot i) = -simpleRoot (δ i)) :
    ∀ y, grp Q w y = -Finsupp.mapDomain δ y := by
  have hlinear : grp Q w = -(dlin Q δ) := by
    ext i j
    simpa [simpleRoot, dlin] using congrArg (fun v : Q.B →₀ ℝ => v j) (hh i)
  intro y
  exact LinearMap.congr_fun hlinear y

section Orbit

variable {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T T' : V → V}

theorem face_subset_verts (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) :
    s ⊆ verts Y := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, hx⟩,
    hY.2 s hs {x} (Finset.singleton_subset_iff.mpr hx)⟩

theorem mem_atoms_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset V} (hs : s ∈ atoms Y T) : s.image e ∈ atoms Y T' := by
  classical
  obtain ⟨hsY, hne, hinv, hmin⟩ := Finset.mem_filter.mp hs
  have image_eq (t : Finset V) (ht : t ∈ Y) :
      (t.image e).image T' = (t.image T).image e := by
    simp only [Finset.image_image]
    exact Finset.image_congr fun x hx => (hT x (face_subset_verts hY ht hx)).symm
  refine Finset.mem_filter.mpr ⟨(he s).2 hsY, hne.image e, (image_eq s hsY).trans ?_, ?_⟩
  · rw [hinv]
  · intro t htY hts htn htinv
    let v := t.image e.symm
    have hv : v.image e = t := by simp [v, Finset.image_image]
    have hvY : v ∈ Y := (he v).mp (by simpa only [hv] using htY)
    have hvs : v ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hts hy)
      simpa using hz
    have hvi : v.image T = v := by
      apply Finset.image_injective e.injective
      rw [← image_eq v hvY, hv, htinv]
    rw [← hv, hmin v hvY hvs (htn.image _) hvi]

noncomputable def onAtom (e : Equiv.Perm V) (a : AtomOf V) : AtomOf V :=
  ⟨a.val.image e⟩

theorem mem_orbit_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) :
    s.image (onAtom e) ∈ orbitC Y T' := by
  classical
  obtain ⟨hsub, hunion⟩ := Finset.mem_filter.mp hs
  have hsub' := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hsub' ha)
    exact Finset.mem_map.mpr ⟨_, mem_atoms_image hY e he hT ht, rfl⟩
  · have h : (s.image (onAtom e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxb
        exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨a, ha, hy⟩, rfl⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_biUnion.mpr ⟨onAtom e a, Finset.mem_image_of_mem _ ha,
          Finset.mem_image_of_mem _ hya⟩
    rw [h]
    exact (he _).2 hunion

theorem orbit_complex (hY : IsComplex Y) (f : V → V) : IsComplex (orbitC Y f) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨by simp, by simpa using hY.1⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hs₁)),
    hY.2 _ hs₂ _ (by
      intro x hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, hts ha, hax⟩)⟩

theorem perm_iso {X Z : Finset (Finset V)} (hX : IsComplex X) (hZ : IsComplex Z)
    (p : Equiv.Perm V) (h : ∀ s : Finset V, s ∈ X ↔ s.image p ∈ Z) : SimpIso X Z := by
  classical
  have hv (x : V) : x ∈ verts X ↔ p x ∈ verts Z := by
    have sing (A : Finset (Finset V)) (a : V) : a ∈ verts A ↔ {a} ∈ A := by
      refine ⟨fun m => (Finset.mem_filter.mp m).2, fun m => Finset.mem_filter.mpr ⟨?_, m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨{a}, m, Finset.mem_singleton_self a⟩
    simpa only [sing, Finset.image_singleton] using h {x}
  let e : verts X ≃ verts Z :=
    { toFun := fun x => ⟨p x, (hv x).mp x.property⟩
      invFun := fun y => ⟨p.symm y, (hv _).mpr (by simpa using y.property)⟩
      left_inv := by intro x; apply Subtype.ext; exact p.symm_apply_apply _
      right_inv := by intro y; apply Subtype.ext; exact p.apply_symm_apply _ }
  refine ⟨e, fun _ hs => face_subset_verts hX hs, fun _ hs => face_subset_verts hZ hs, ?_⟩
  intro s
  rw [h]
  have heq :
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image p =
        (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Z)) := by
    simp only [Finset.map_eq_image, Finset.image_image] <;> rfl
  rw [heq]

theorem orbit_conjugacy (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x)) :
    SimpIso (orbitC Y T) (orbitC Y T') := by
  classical
  have back (s : Finset V) : s.image e.symm ∈ Y ↔ s ∈ Y := by
    simpa [Finset.image_image] using (he (s.image e.symm)).symm
  have hback (x : V) (hx : x ∈ verts Y) : e.symm (T' x) = T (e.symm x) := by
    have hs : {x} ∈ Y := (Finset.mem_filter.mp hx).2
    have hs' : {e.symm x} ∈ Y := by simpa using (back _).2 hs
    have hv := face_subset_verts hY hs' (Finset.mem_singleton_self _)
    apply e.injective
    simpa using (hT _ hv).symm
  have inverse (q : Equiv.Perm V) (a : AtomOf V) : onAtom q.symm (onAtom q a) = a := by
    cases a
    simp [onAtom, Finset.image_image]
  let p : Equiv.Perm (AtomOf V) :=
    { toFun := onAtom e
      invFun := onAtom e.symm
      left_inv := inverse e
      right_inv := inverse e.symm }
  apply perm_iso (orbit_complex hY T) (orbit_complex hY T') p
  intro s
  refine ⟨mem_orbit_image hY e he hT, fun h => ?_⟩
  have hh := mem_orbit_image hY e.symm back hback h
  change (s.image p).image p.symm ∈ _ at hh
  simpa [Finset.image_image] using hh

end Orbit

abbrev V (Q : CoxFactor) := CPFVtx Q.B

theorem act_one_v (Q : CoxFactor) (x : V Q) : act Q.cs 1 x = x := by
  cases x
  simp [act]

theorem act_mul_v (Q : CoxFactor) (g h : Q.G) (x : V Q) :
    act Q.cs (g*h) x = act Q.cs g (act Q.cs h x) := by
  simp [act, map_mul]

noncomputable def actPerm (Q : CoxFactor) (g : Q.G) : Equiv.Perm (V Q) where
  toFun := act Q.cs g
  invFun := act Q.cs g⁻¹
  left_inv x := by rw [← act_mul_v, inv_mul_cancel, act_one_v]
  right_inv x := by rw [← act_mul_v, mul_inv_cancel, act_one_v]

theorem dact_one_v (Q : CoxFactor) (x : V Q) : dact (1 : Equiv.Perm Q.B) x = x := by
  cases x
  simp [dact]

theorem opposition_linear (Q : CoxFactor) (δ : Equiv.Perm Q.B) (ho : ∀ i, δ i = F16.opp Q.cs Set.univ i) (x : Q.B →₀ ℝ) :
    grp Q (longest Q.cs Set.univ) x = -Finsupp.mapDomain δ x := by
  apply longest_action_of_simples
  intro i
  rw [ho i]
  exact F9.longest_simpleRoot Q.cs i

theorem longest_power (Q : CoxFactor) {m : ℕ} (hm : Q.chi.order = 2*m) :
    longest Q.cs Set.univ = (Q.chi.prod true * Q.chi.prod false)^m := by
  have h₁ := (F9.lemmaAW_word Q.cs Q.irr ⟨Q.chi.colour, Q.chi.comm⟩).1
  change F9.altProd (Q.chi.prod true) (Q.chi.prod false) Q.chi.order = longest Q.cs Set.univ at h₁
  rw [hm, even_word] at h₁
  exact h₁.symm

end HalfTurn

/-- Choose a generic vector in the fixed subspace and put the fixed subspace in a standard chamber. -/
theorem normalize_untwisted (v : Q.G) : ∃ g : Q.G, ∃ L, IsNF Q L (g*v*g⁻¹) 1 := by
  classical
  let U := LinearMap.ker (grp Q v - LinearMap.id)
  have hm (x : Q.B →₀ ℝ) : x∈U ↔ grp Q v x=x := by
    change (grp Q v - (LinearMap.id : Module.End ℝ (Q.B →₀ ℝ))) x=0 ↔ _
    simp only [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  obtain ⟨q,hq,hqgen⟩ := F49.OptStab.exists_generic Q.cs U
  obtain ⟨g,S,hnf,_⟩ := U04Aux.normalize_at_vector Q v q ((hm q).1 hq) (by
    intro x hx w hw
    apply ((F49.stab_subspace Q.cs U w).2 ?_) x ((hm x).2 hx)
    let D : Submodule ℝ (Q.B →₀ ℝ) := Submodule.span ℝ {q}
    have hD := (F49.stab_subspace Q.cs D w).1 (fun x hx => by
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      change grp Q w (c • q) = c • q
      rw [map_smul,show grp Q w q=q from hw])
    apply Subgroup.closure_mono ?_ hD
    rintro t ⟨ht,hf⟩
    exact ⟨ht,hqgen t ht (hf q (Submodule.subset_span (Set.mem_singleton q)))⟩)
  exact ⟨g,S,hnf⟩

theorem conjugate_piece (g : Q.G) : SimpIso (piece Q (some F) u 1) (piece Q (some F) (g*u*g⁻¹) 1) := by
  classical
  let e := HalfTurn.actPerm Q g
  apply HalfTurn.orbit_conjugacy (F16.cpf_isComplex Q.cs Q.chi) e
  · intro s
    have hface (v : Q.G) (s : Finset (CPFVtx Q.B)) (hs : s∈cpf Q.cs Q.chi) :
        s.image (HalfTurn.actPerm Q v) ∈ cpf Q.cs Q.chi := F16.act_mem_cpf Q.cs Q.chi _ hs v
    refine ⟨fun hs => ?_,hface g s⟩
    have hh := hface g⁻¹ _ hs
    have hcan (x : CPFVtx Q.B) : HalfTurn.actPerm Q g⁻¹ (e x) = x := by
      change act Q.cs g⁻¹ (act Q.cs g x)=x
      rw [← HalfTurn.act_mul_v,inv_mul_cancel,HalfTurn.act_one_v]
    simpa only [Finset.image_image,Function.comp_def,hcan,Finset.image_id'] using hh
  · intro x hx
    have ht (w : Q.G) (x : CPFVtx Q.B) : pieceT Q (some F) w 1 x = Fx Q.chi F (act Q.cs w x) := by
      change Fx Q.chi F (act Q.cs w (dact 1 x)) = _
      rw [HalfTurn.dact_one_v]
    rw [ht,ht]
    change act Q.cs g (Fx Q.chi F (act Q.cs u x)) = Fx Q.chi F (act Q.cs (g*u*g⁻¹) (act Q.cs g x))
    rw [← (F44.jvtgt Q F).2.1 g _ (F44.Vert.act_mem_verts Q.cs Q.chi u hx),← HalfTurn.act_mul_v,← HalfTurn.act_mul_v]
    rw [show (g*u*g⁻¹)*g=g*u from by group]

end Extreme

end U04Aux

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U07Aux

/-- The common-face coefficients of positive weight suffice for this test. -/
theorem abs_wall_of_sign {ι : Type*} (W : Finset ι) (c f : ι → ℝ) {ta tb A B : ℝ}
    (ha : 0 ≤ ta) (hb : 0 ≤ tb) (h : ta * A + tb * B = ∑ i ∈ W, c i * f i)
    (hs : (∀ i ∈ W, 0 < c i → 0 ≤ f i) ∨ (∀ i ∈ W, 0 < c i → f i ≤ 0)) :
    ∑ i ∈ W, c i * |f i| ≤ ta * |A| + tb * |B| := by
  rcases hs with hs | hs
  · calc
      _ ≤ ∑ i ∈ W, c i * f i := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hc : 0 < c i
        · rw [abs_of_nonneg (hs i hi hc)]
        · exact mul_le_mul_of_nonpos_left (le_abs_self _) (le_of_not_gt hc)
      _ = _ := h.symm
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) ha)
                          (mul_le_mul_of_nonneg_left (le_abs_self _) hb)
  · calc
      _ ≤ ∑ i ∈ W, -(c i * f i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_neg]
        by_cases hc : 0 < c i
        · rw [abs_of_nonpos (hs i hi hc)]
        · exact mul_le_mul_of_nonpos_left (neg_le_abs _) (le_of_not_gt hc)
      _ = -(ta * A + tb * B) := by rw [Finset.sum_neg_distrib, h]
      _ = ta * (-A) + tb * (-B) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) ha)
                          (mul_le_mul_of_nonneg_left (neg_le_abs _) hb)

theorem eval_wall (Q : CoxFactor) (r : Q.B →₀ ℝ) {W : Finset (Q.B →₀ ℝ)}
    {a b : Q.B →₀ ℝ} {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (heq : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ i ∈ W, c i • HXRF.lam Q i) :
    ta * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r +
      tb * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q b) r =
      ∑ i ∈ W, c i * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q i) r := by
  let e := (F16.CoxeterMatrix.geometricForm Q.M).flip r
  simpa [e, map_add, map_smul, map_sum] using congrArg (fun x => e x) heq

theorem wall_card (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a : Q.B →₀ ℝ}
    (ha : a ∉ W) (hC : IsCluster Q (insert a W)) : W.card + 1 = Fintype.card Q.B := by
  obtain ⟨_, g, hg, hsub, hcard⟩ := F60.gamma_pure Q.cs Q.chi _ hC.1
  rw [← hC.2 g hg hsub, Finset.card_insert_of_notMem ha] at hcard
  exact hcard

theorem block_coord (Q : CoxFactor) (e : Bool) (v : Q.B →₀ ℝ) (i : Q.B) :
    (grp Q (Q.chi.prod e) v) i =
      if Q.chi.colour i = e then v i - 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v else v i := by
  classical
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hv := congrArg (fun z : Q.B →₀ ℝ => z i) (F20.Glue.prod_apply Q.cs χ e v)
  change grp Q (Q.chi.prod e) v i =
    (v - ∑ j ∈ Finset.univ.filter (fun j => Q.chi.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) v) • simpleRoot j) i at hv
  rw [hv, Finsupp.sub_apply]
  change v i - (Finsupp.applyAddHom i) _ = _
  rw [map_sum]
  by_cases hi : Q.chi.colour i = e <;>
    simp [hi, simpleRoot, Finsupp.single_apply]

theorem lam_coord (Q : CoxFactor) (a : Q.B →₀ ℝ) (i : Q.B) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i) =
      if Q.chi.colour i = true then a i else -a i := by
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hw : Q.chi.prod false * Q.chi.prod false = 1 := F20.Glue.prod_mul_self Q.cs χ false
  let y := HXRF.lam Q a
  have h1 : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ _) = _
    rw [← Module.End.mul_apply, ← map_mul, cw, hw, map_one, Module.End.one_apply]
  have h2 := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
  rw [map_mul, Module.End.mul_apply] at h2
  change xv Q.chi a - grp Q (Q.chi.prod true) y = a at h2
  rw [← h1] at h2
  have h := congrArg (fun z : Q.B →₀ ℝ => z i) h2
  change grp Q (Q.chi.prod false) y i - grp Q (Q.chi.prod true) y i = a i at h
  rw [block_coord, block_coord] at h
  have hc : F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := F20.Glue.geometricForm_comm _ _
  rw [hc]
  cases he : Q.chi.colour i <;> simp [he] at h ⊢ <;> linarith

theorem compat_neg_simple (Q : CoxFactor) (i : Q.B) (b : Q.B →₀ ℝ) (hb : b ∈ aPos Q.cs)
    (hc : Compat Q.chi (-simpleRoot i) b) : b i = 0 := by
  exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i b hb).mp hc

theorem lam_pairing (Q : CoxFactor) (a r : Q.B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r =
      ∑ i, (if Q.chi.colour i = true then a i else -a i) * r i := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs =>
    simp only [map_add, mul_add, Finsupp.add_apply, Finset.sum_add_distrib, hr, hs]
  | single j b =>
    have h : Finsupp.single j b = b • simpleRoot j := by
      simp [simpleRoot, Finsupp.smul_single]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, h, map_smul, smul_eq_mul, ← lam_coord Q a j]
      ring
    · intro i _ hij
      simp [hij.symm]
    · simp

theorem root_sign (Q : CoxFactor) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
    IsNonneg r ∨ IsNonneg (-r) := by
  obtain ⟨w, i, rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · exact Or.inl (F20.Glue.nonneg_of_length_lt Q.cs w i (by omega))
  · right
    have hs : w * Q.cs.simple i * Q.cs.simple i = w := by simp [mul_assoc]
    have hn := F20.Glue.nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by rw [hs]; omega)
    rw [F20.Glue.geometricRepresentation_mul_apply, F20.Glue.geometricRepresentation_simple_apply,
      F20.Glue.geometricForm_simpleRoot_self] at hn
    simp only [mul_one, two_smul, sub_add_cancel_left, map_neg] at hn
    exact hn

theorem form_invariant (Q : CoxFactor) (w : Q.G) (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q w x) (grp Q w y) =
      F16.CoxeterMatrix.geometricForm Q.M x y := by
  obtain ⟨l, rfl⟩ := Q.cs.wordProd_surjective w
  induction l with
  | nil => simp [grp]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons]
    change F20.CoxeterMatrix.geometricForm Q.M
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ x)
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ y) = _
    rw [F20.Glue.geometricRepresentation_mul_apply, F20.Glue.geometricRepresentation_mul_apply,
      F20.Glue.geometricRepresentation_simple_apply, F20.Glue.geometricRepresentation_simple_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      F20.Glue.geometricForm_simpleRoot_self, mul_one]
    rw [F20.Glue.geometricForm_comm (F20.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.wordProd l) x)
      (F20.simpleRoot i)]
    convert ih using 1
    ring_nf
    rfl

theorem root_action (Q : CoxFactor) (w : Q.G) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
    grp Q w r ∈ roots Q.cs := by
  obtain ⟨g, i, rfl⟩ := hr
  exact ⟨w * g, i, DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) w g) _⟩

theorem block_involution (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod e) (grp Q (Q.chi.prod e) x) = x := by
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hw : Q.chi.prod e * Q.chi.prod e = 1 := F20.Glue.prod_mul_self Q.cs χ e
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ x) = x
  rw [← Module.End.mul_apply, ← map_mul, hw, map_one, Module.End.one_apply]

theorem lam_iff (Q : CoxFactor) (a y : Q.B →₀ ℝ) :
    HXRF.lam Q a = y ↔ grp Q (Q.chi.prod false) y - grp Q (Q.chi.prod true) y = a := by
  let t := grp Q (Q.chi.prod false)
  let b := grp Q (Q.chi.prod true)
  have hx (z) : xv Q.chi a = z ↔ z - b (t z) = a := by
    let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
    have he := F20.Glue.xv_eq_iff Q.cs χ a z
    rw [map_mul, Module.End.mul_apply] at he
    exact he
  constructor
  · rintro rfl
    change t (t (xv Q.chi a)) - b (t (xv Q.chi a)) = a
    rw [show t (t (xv Q.chi a)) = xv Q.chi a from block_involution Q false _]
    exact (hx _).mp rfl
  · intro h
    have hz : xv Q.chi a = t y := (hx _).mpr (by
      rw [show t (t y) = y from block_involution Q false y]
      exact h)
    change t (xv Q.chi a) = y
    rw [hz]
    exact block_involution Q false y

theorem lam_block (Q : CoxFactor) (a : Q.B →₀ ℝ) (e : Bool) :
    HXRF.lam Q (grp Q (Q.chi.prod e) a) = -grp Q (Q.chi.prod (!e)) (HXRF.lam Q a) := by
  apply (lam_iff Q _ _).mpr
  have hx := (lam_iff Q a _).mp rfl
  conv_rhs => rw [← hx, map_sub]
  cases e <;> simp only [Bool.not_true, Bool.not_false, map_neg, block_involution] <;> abel

def LevelSigns (Q : CoxFactor) (l : ℕ) : Prop :=
  ∀ r ∈ roots Q.cs, (∀ a ∈ lev Q.chi l, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r) ∨
    (∀ a ∈ lev Q.chi l, F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r ≤ 0)

theorem level_step (Q : CoxFactor) (l l' : ℕ) (e : Bool)
    (he : (grp Q (Q.chi.prod e)) '' lev Q.chi l = lev Q.chi l')
    (h : LevelSigns Q l) : LevelSigns Q l' := by
  intro r hr
  let t := grp Q (Q.chi.prod (!e))
  have hpair (a : Q.B →₀ ℝ) :
      F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (grp Q (Q.chi.prod e) a)) r =
        -F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (t r) := by
    rw [lam_block, map_neg, LinearMap.neg_apply]
    have hinv := form_invariant Q (Q.chi.prod (!e)) (HXRF.lam Q a) (t r)
    change F16.CoxeterMatrix.geometricForm Q.M (t (HXRF.lam Q a)) (t (t r)) = _ at hinv
    rw [show t (t r) = r from block_involution Q _ _] at hinv
    exact congrArg Neg.neg hinv
  rcases h (t r) (root_action Q _ r hr) with h | h
  · right
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    rw [hpair]
    exact neg_nonpos.mpr (h a ha)
  · left
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    rw [hpair]
    exact neg_nonneg.mpr (h a ha)

theorem level_base (Q : CoxFactor) (l : ℕ) (hl : l ≤ 1) : LevelSigns Q l := by
  intro r hr
  have pair : ∀ a ∈ lev Q.chi l, ∃ i, 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r = r i := by
    intro a ha
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · change a ∈ (Rphi Q.chi)^[0] '' {a | ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i} at ha
      obtain ⟨b, ⟨i, hi, rfl⟩, rfl⟩ := ha
      refine ⟨i, ?_⟩
      change 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (-simpleRoot i)) r = _
      rw [lam_pairing]
      rw [Finset.sum_eq_single i]
      · simp [hi, simpleRoot]
      · intro j _ hji
        simp [simpleRoot, hji.symm]
      · simp
    · change a ∈ (Rphi Q.chi)^[0] '' {a | ∃ i, Q.chi.colour i = true ∧ a = simpleRoot i} at ha
      obtain ⟨b, ⟨i, hi, rfl⟩, rfl⟩ := ha
      refine ⟨i, ?_⟩
      change 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (simpleRoot i)) r = _
      rw [lam_pairing, Finset.sum_eq_single i]
      · simp [hi, simpleRoot]
      · intro j _ hji
        simp [simpleRoot, hji.symm]
      · simp
  rcases root_sign Q r hr with h | h
  · left
    intro a ha
    obtain ⟨i, hi⟩ := pair a ha
    linarith [h i]
  · right
    intro a ha
    obtain ⟨i, hi⟩ := pair a ha
    have hneg : 0 ≤ -(r i) := h i
    linarith

theorem level_signs (Q : CoxFactor) (l : ℕ) (hl : l ≤ Q.chi.order + 1) : LevelSigns Q l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hbase : l ≤ 1
    · exact level_base Q l hbase
    · let m := l - 2
      have hm : m ≤ Q.chi.order := by dsimp [m]; omega
      have hmid : 1 ≤ Q.chi.order - m := by dsimp [m]; omega
      have hfinal : Q.chi.order + 2 - (Q.chi.order - m) = l := by dsimp [m]; omega
      obtain ⟨hb, hw, _⟩ := F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)
      have hprev := ih m (by dsimp [m]; omega) (by omega)
      have hstep := level_step Q _ _ false (hw m hm) hprev
      have hend := level_step Q _ _ true (hb _ hmid (by omega)) hstep
      rwa [hfinal] at hend

theorem one_level_wall (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b r : Q.B →₀ ℝ}
    (hr : r ∈ roots Q.cs) {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (hta : 0 < ta) (htb : 0 < tb)
    (heq : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (l : ℕ) (hl : l ≤ Q.chi.order + 1) (hs : ∀ w ∈ W, 0 < c w → w ∈ lev Q.chi l) :
    ∑ w ∈ W, c w * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r| ≤
      ta * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r| +
      tb * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q b) r| := by
  apply abs_wall_of_sign _ _ _ hta.le htb.le (eval_wall Q r heq)
  exact (level_signs Q l hl r hr).imp (fun h w hw hc => h w (hs w hw hc))
    (fun h w hw hc => h w (hs w hw hc))

/-- Evaluation of the signed wall relation on arbitrary ray heights. -/
def wallForm (Q : CoxFactor) (a b : Q.B →₀ ℝ) (W : Finset (Q.B →₀ ℝ))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (h : (Q.B →₀ ℝ) → ℝ) : ℝ :=
  ta * h a + tb * h b - ∑ w ∈ W, c w * h w

/-- Wall relations whose positive common-face coefficients all lie on one belt level.
Positive rescaling is included through the freely chosen coefficients. -/
def beltRelations (Q : CoxFactor) : Set (((Q.B →₀ ℝ) → ℝ) → ℝ) :=
  {z | ∃ a b W ta tb c l, 0 < ta ∧ 0 < tb ∧ l ≤ Q.chi.order + 1 ∧
    ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w ∧
    (∀ w ∈ W, 0 < c w → w ∈ lev Q.chi l) ∧ z = wallForm Q a b W ta tb c}

theorem abs_of_decomposition (Q : CoxFactor) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs)
    {z : ((Q.B →₀ ℝ) → ℝ) → ℝ} (hz : z ∈ AddSubmonoid.closure (beltRelations Q)) :
    0 ≤ z (fun w => |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r|) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨a, b, W, ta, tb, c, l, ha, hb, hl, he, hc, rfl⟩ := hz
    exact sub_nonneg.mpr (one_level_wall Q hr ha hb he l hl hc)
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy

theorem decompose_of_positive_sum (Q : CoxFactor) {ι : Type} (I : Finset ι)
    (μ : ι → ℝ) (hμ : ∀ i ∈ I, 0 < μ i) (z : ι → (((Q.B →₀ ℝ) → ℝ) → ℝ))
    (hz : ∀ i ∈ I, z i ∈ beltRelations Q) :
    ∑ i ∈ I, μ i • z i ∈ AddSubmonoid.closure (beltRelations Q) := by
  apply AddSubmonoid.sum_mem
  intro i hi
  apply AddSubmonoid.subset_closure
  obtain ⟨a,b,W,ta,tb,c,l,ha,hb,hl,he,hc,hrow⟩ := hz i hi
  refine ⟨a,b,W,μ i * ta,μ i * tb,fun w => μ i * c w,l,
    mul_pos (hμ i hi) ha, mul_pos (hμ i hi) hb, hl, ?_, ?_, ?_⟩
  · simpa only [smul_add, Finset.smul_sum, smul_smul] using congrArg (fun x => μ i • x) he
  · intro w hw hp
    exact hc w hw ((mul_pos_iff_of_pos_left (hμ i hi)).mp hp)
  · funext h
    rw [hrow]
    change μ i * (_ + _ - _) = _ + _ - _
    simp only [mul_sub, mul_add, Finset.mul_sum, mul_assoc]

theorem relation_on_labels (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ta • a + tb • b = ∑ w ∈ W, c w • w := by
  let d := grp Q (Q.chi.prod false) - grp Q (Q.chi.prod true)
  have hd (v) : d (HXRF.lam Q v) = v := (lam_iff Q v _).mp rfl
  simpa only [map_add, map_smul, map_sum, hd] using congrArg (fun y => d y) he

theorem coord_zero_of_common_negative (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) {i : Q.B} (hi : -simpleRoot i ∈ f)
    {b : Q.B →₀ ℝ} (hb : b ∈ f) (hne : b ≠ -simpleRoot i) : b i = 0 := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  obtain ⟨hsub, hcomp⟩ := Finset.mem_filter.mp hf
  exact compat_neg_simple Q i b (Finset.mem_powerset.mp hsub hb) (hcomp _ hi _ hb hne.symm)

theorem coeff_zero_of_common_negative (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    {i : Q.B} (hi : -simpleRoot i ∈ W) : c (-simpleRoot i) = 0 := by
  have az := coord_zero_of_common_negative Q hA.1 (Finset.mem_insert_of_mem hi)
    (Finset.mem_insert_self _ _) (fun h => ha (h ▸ hi))
  have bz := coord_zero_of_common_negative Q hB.1 (Finset.mem_insert_of_mem hi)
    (Finset.mem_insert_self _ _) (fun h => hb (h ▸ hi))
  have h := congrArg (Finsupp.applyAddHom i) (relation_on_labels Q he)
  simp only [map_add, map_sum, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
    az, bz, mul_zero, add_zero] at h
  rw [Finset.sum_eq_single_of_mem (-simpleRoot i) hi] at h
  · simpa [simpleRoot] using h
  · intro j hj hne
    rw [coord_zero_of_common_negative Q hA.1 (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_of_mem hj) hne, mul_zero]

noncomputable def tau (Q : CoxFactor) (e : Bool) : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) :=
  F20.tauC (cs := Q.cs) ⟨Q.chi.colour, Q.chi.comm⟩ e

def NegSimple (Q : CoxFactor) (a : Q.B →₀ ℝ) : Prop := ∃ i, a = -simpleRoot i

theorem tau_invol (Q : CoxFactor) (e : Bool) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    tau Q e (tau Q e a) = a :=
  (F20.tau_eq Q.cs ⟨Q.chi.colour, Q.chi.comm⟩).2.2.2 e a ha

theorem tau_linear (Q : CoxFactor) (e : Bool) (a : Q.B →₀ ℝ) (ha : ¬ NegSimple Q a) :
    tau Q e a = grp Q (Q.chi.prod e) a := by
  unfold tau F20.tauC
  split
  · rename_i hx
    obtain ⟨i, _, hi⟩ := hx
    exact (ha ⟨i, hi⟩).elim
  · rfl

theorem labels_in_ap (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) :
    f ⊆ aPos Q.cs := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1

theorem tau_face (Q : CoxFactor) (e : Bool) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) :
    f.image (tau Q e) ∈ gammaC Q.chi := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let F := if e then Refl.S else Refl.SR
  let v := fun a => (⟨a, grp Q 1 (xv Q.chi a)⟩ : CPFVtx Q.B)
  have hcpf : f.image v ∈ cpf Q.cs Q.chi := by
    apply Finset.mem_image.mpr
    exact ⟨(f,1), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩
  have hsub : f.image v ⊆ verts (cpf Q.cs Q.chi) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hcpf, hz⟩,
      (cpf_isComplex Q.cs Q.chi).2 _ hcpf _ (Finset.singleton_subset_iff.mpr hz)⟩
  have hnew := ((F44.jvtgt Q F).1.2 _ hsub).mp hcpf
  obtain ⟨⟨g,w⟩, hg, he⟩ := Finset.mem_image.mp hnew
  have him := congrArg (Finset.image CPFVtx.root) he
  simp only [Finset.image_image, Function.comp_def] at him
  change g.image id = f.image (fun a => (Fx Q.chi F (v a)).root) at him
  rw [Finset.image_id] at him
  have ht : f.image (tau Q e) = f.image (fun a => (Fx Q.chi F (v a)).root) := by
    apply Finset.image_congr
    intro a ha
    have hτ := F20.tau_eq Q.cs ⟨Q.chi.colour, Q.chi.comm⟩
    cases e with
    | false => exact (hτ.2.2.1 a (labels_in_ap Q hf ha)).symm
    | true => exact (hτ.1 a).symm
  rw [ht, ← him]
  exact (Finset.mem_product.mp hg).1

theorem tau_cluster (Q : CoxFactor) (e : Bool) {f : Finset (Q.B →₀ ℝ)} (hf : IsCluster Q f) :
    IsCluster Q (f.image (tau Q e)) := by
  refine ⟨tau_face Q e f hf.1, ?_⟩
  intro g hg hsub
  apply Finset.eq_of_subset_of_card_le hsub
  obtain ⟨_, f', hf', hsub', hc⟩ := F60.gamma_pure Q.cs Q.chi f hf.1
  rw [← hf.2 f' hf' hsub'] at hc
  rw [Finset.card_image_of_injOn, hc]
  · exact (F60.gamma_pure Q.cs Q.chi g hg).1
  · intro a ha b hb he
    simpa only [tau_invol Q e (labels_in_ap Q hf.1 ha), tau_invol Q e (labels_in_ap Q hf.1 hb)]
      using congrArg (tau Q e) he

theorem tau_pairing (Q : CoxFactor) (e : Bool) (a r : Q.B →₀ ℝ) (ha : ¬ NegSimple Q a) :
    |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (tau Q e a)) (grp Q (Q.chi.prod (!e)) r)| =
      |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r| := by
  rw [tau_linear Q e a ha, lam_block, map_neg, LinearMap.neg_apply, abs_neg, form_invariant]

def PairConv (Q : CoxFactor) (a b : Q.B →₀ ℝ) : Prop :=
  ∀ r ∈ roots Q.cs, ∀ W : Finset (Q.B →₀ ℝ), a ∉ W → b ∉ W → a ≠ b →
    IsCluster Q (insert a W) → IsCluster Q (insert b W) →
    ∀ (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ), 0 < ta → 0 < tb →
    ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w →
    0 ≤ wallForm Q a b W ta tb c (fun w => |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r|)

theorem pair_step (Q : CoxFactor) (e : Bool) (a b : Q.B →₀ ℝ)
    (ha : ¬ NegSimple Q a) (hb : ¬ NegSimple Q b) (h : PairConv Q (tau Q e a) (tau Q e b)) :
    PairConv Q a b := by
  classical
  intro r hr W aout bout hab hA hB ta tb c hta htb he
  let t := tau Q e
  let g := grp Q (Q.chi.prod (!e))
  have aap := labels_in_ap Q hA.1 (Finset.mem_insert_self a W)
  have bap := labels_in_ap Q hB.1 (Finset.mem_insert_self b W)
  have wap {w} (hw : w ∈ W) := labels_in_ap Q hA.1 (Finset.mem_insert_of_mem hw)
  have ti {x y} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) (he : t x = t y) : x = y := by
    exact (tau_invol Q e hx).symm.trans ((congrArg t he).trans (tau_invol Q e hy))
  have hs {x} (hx : x ∈ aPos Q.cs) (hxW : x ∉ W) : t x ∉ W.image t := by
    rintro hh
    obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp hh
    exact hxW ((ti (wap hy) hx hey) ▸ hy)
  have hA' : IsCluster Q (insert (t a) (W.image t)) := by
    simpa only [Finset.image_insert] using tau_cluster Q e hA
  have hB' : IsCluster Q (insert (t b) (W.image t)) := by
    simpa only [Finset.image_insert] using tau_cluster Q e hB
  have htinj : Set.InjOn t ↑W := fun x hx y hy => ti (wap hx) (wap hy)
  have hwt {w} (hw : w ∈ W) (hc : c w ≠ 0) : ¬ NegSimple Q w := by
    rintro ⟨i, rfl⟩
    exact hc (coeff_zero_of_common_negative Q aout bout hA hB he hw)
  have hlin {w} (hw : ¬ NegSimple Q w) : HXRF.lam Q (t w) = -(g (HXRF.lam Q w)) := by
    rw [show t w = _ from tau_linear Q e w hw, lam_block]
  have hrel : ta • HXRF.lam Q (t a) + tb • HXRF.lam Q (t b) =
      ∑ w ∈ W.image t, c (t w) • HXRF.lam Q w := by
    rw [Finset.sum_image htinj, hlin ha, hlin hb, smul_neg, smul_neg, ← neg_add]
    have he' := congrArg (fun x => g x) he
    simp only [map_add, map_smul, map_sum] at he'
    rw [he', ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [show t (t w) = w from tau_invol Q e (wap hw)]
    by_cases hc : c w = 0
    · simp [hc]
    · rw [hlin (hwt hw hc), smul_neg]
  have hi := h (g r) (root_action Q _ r hr) (W.image t) (hs aap aout) (hs bap bout)
    (fun hh => hab (ti aap bap hh)) hA' hB' ta tb (fun w => c (t w)) hta htb hrel
  unfold wallForm at hi ⊢
  rw [Finset.sum_image htinj] at hi
  dsimp only [t, g] at hi
  rw [tau_pairing Q e a r ha, tau_pairing Q e b r hb] at hi
  apply le_trans hi
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [tau_invol Q e (wap hw)]
  by_cases hc : c w = 0
  · simp [hc]
  · rw [tau_pairing Q e w r (hwt hw hc)]

theorem reaches_negative (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    ∃ k : ℕ, NegSimple Q ((Rphi Q.chi)^[k] a) := by
  classical
  obtain ⟨l, ⟨hl,hal⟩, _⟩ := (F44.levels_L1 Q).2.1 a ha
  let R := Rphi Q.chi
  let N := Q.chi.order + 2
  have hrepr : ∃ m ≤ N, ∃ i, R^[m] (-simpleRoot i) = a := by
    unfold lev at hal
    split at hal
    · obtain ⟨v, ⟨i, hi, rfl⟩, he⟩ := hal
      exact ⟨l / 2, by dsimp [N]; omega, i, he⟩
    · obtain ⟨v, ⟨i, hi, rfl⟩, he⟩ := hal
      have hfirst : R (-simpleRoot i) = simpleRoot i := by
        change Rphi Q.chi (-simpleRoot i) = _
        unfold Rphi
        split
        · exact neg_neg _
        · split
          · exact neg_neg _
          · rename_i hno
            exact (hno ⟨i, hi, rfl⟩).elim
      refine ⟨l / 2 + 1, by dsimp [N]; omega, i, ?_⟩
      rw [Function.iterate_succ_apply, hfirst]
      exact he
  obtain ⟨m, hm, i, rfl⟩ := hrepr
  refine ⟨N - m, i, ?_⟩
  change R^[N - m] (R^[m] (-simpleRoot i)) = _
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  apply (F47.rot_order_gamma Q.cs Q.chi (F44.levels_L1 Q)).1
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem pair_swap (Q : CoxFactor) {a b : Q.B →₀ ℝ} (h : PairConv Q a b) : PairConv Q b a := by
  intro r hr W hb ha hne hB hA tb ta c htb hta he
  have hh := h r hr W ha hb hne.symm hA hB ta tb c hta htb ((add_comm _ _).trans he)
  simpa only [wallForm, add_comm] using hh

theorem conv_of_negative (Q : CoxFactor) (hN : ∀ i b, PairConv Q (-simpleRoot i) b) : CONV Q := by
  have hbase {a b} : NegSimple Q a ∨ NegSimple Q b → PairConv Q a b := by
    rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact hN i _
    · exact pair_swap Q (hN i _)
  have hd (k : ℕ) : ∀ a b, NegSimple Q ((Rphi Q.chi)^[k] a) → PairConv Q a b := by
    induction k with
    | zero => exact fun a b ha => hbase (Or.inl ha)
    | succ k ih =>
      intro a b hk
      by_cases he : NegSimple Q a ∨ NegSimple Q b
      · exact hbase he
      push Not at he
      apply pair_step Q false a b he.1 he.2
      by_cases he' : NegSimple Q (tau Q false a) ∨ NegSimple Q (tau Q false b)
      · exact hbase he'
      push Not at he'
      apply pair_step Q true _ _ he'.1 he'.2
      have hR (x) : Rphi Q.chi x = tau Q true (tau Q false x) :=
        (F20.tau_eq Q.cs ⟨Q.chi.colour, Q.chi.comm⟩).2.1 x
      rw [← hR, ← hR]
      exact ih _ _ (by simpa only [Function.iterate_succ_apply] using hk)
  intro r hr W a b ha hb hab hA hB ta tb c hta htb he
  obtain ⟨k,hk⟩ := reaches_negative Q (labels_in_ap Q hA.1 (Finset.mem_insert_self _ _))
  exact sub_nonneg.mp (hd k a b hk r hr W ha hb hab hA hB ta tb c hta htb he)

theorem reflection_fixed (Q : CoxFactor) (w : Q.G) (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (w * Q.cs.simple i * w⁻¹) x = x ↔
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) x = 0 := by
  let y := grp Q w⁻¹ x
  have hy : grp Q w y = x := Representation.self_inv_apply _ _ _
  have hinj : Function.Injective (grp Q w) := by
    intro p q hpq
    have he := congrArg (grp Q w⁻¹) hpq
    simpa only [grp, Representation.inv_self_apply] using he
  have hconj : grp Q (w * Q.cs.simple i * w⁻¹) x = grp Q w (grp Q (Q.cs.simple i) y) := by
    simp only [grp, map_mul, Module.End.mul_apply, y]
  have heval : F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) x =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := by
    conv_lhs => rw [← hy]
    exact form_invariant Q w _ _
  rw [heval, hconj]
  conv_lhs => rhs; rw [← hy]
  rw [hinj.eq_iff]
  change F20.CoxeterSystem.geometricRepresentation Q.cs _ y = y ↔ _
  rw [F20.Glue.geometricRepresentation_simple_apply]
  have hn : F20.simpleRoot i ≠ 0 := by simp [F20.simpleRoot]
  change y - (2 * F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) y) • F20.simpleRoot i = y ↔
    F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) y = 0
  simp [hn]

theorem wall_normal (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W)) :
    ∃ r ∈ roots Q.cs, (∀ w ∈ W, F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q w) = 0) ∧
      F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q a) ≠ 0 ∧
      F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q b) ≠ 0 := by
  have hst {x} (hx : x ∉ W) (hC : IsCluster Q (insert x W)) :=
    F60.cluster_stab Q.cs Q.chi (insert x W) hC.1
      (by rw [Finset.card_insert_of_notMem hx]; exact wall_card Q hx hC)
  obtain ⟨t, ht, hfix⟩ := (hst ha hA).2 a (Finset.mem_insert_self _ _)
  obtain ⟨w, i, hti⟩ := ht
  let r₀ := grp Q w (simpleRoot i)
  have hr : r₀ ∈ roots Q.cs := ⟨w,i,rfl⟩
  refine ⟨grp Q (cw Q) r₀, root_action Q _ _ hr, ?_⟩
  have hbet (y) : F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) r₀) (HXRF.lam Q y) = 0 ↔
      grp Q t (xv Q.chi y) = xv Q.chi y := by
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) r₀) (grp Q (cw Q) _) = 0 ↔ _
    rw [form_invariant, hti]
    exact (reflection_fixed Q w i _).symm
  have hall (z) (hz : z ∈ W) : grp Q t (xv Q.chi z) = xv Q.chi z := by
    apply (hfix t).mpr (Or.inr rfl)
    simp only [Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun heq => ha (heq ▸ hz), Or.inr hz⟩
  have hnot {x} (hx : x ∉ W) (hC : IsCluster Q (insert x W)) :
      F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) r₀) (HXRF.lam Q x) ≠ 0 := by
    intro hzero
    have ht1 := (hst hx hC).1 t (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hbet _).mp hzero
      · exact hall y hy)
    have hff : grp Q t r₀ = r₀ := by change F16.CoxeterSystem.geometricRepresentation Q.cs t r₀ = r₀; rw [ht1, map_one, Module.End.one_apply]
    rw [hti] at hff
    have horth := (reflection_fixed Q w i r₀).mp hff
    rw [show F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) r₀ =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) from form_invariant Q w _ _] at horth
    have hunit : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 :=
      F20.Glue.geometricForm_simpleRoot_self i
    linarith
  exact ⟨fun w hw => (hbet w).mpr (hall w hw), hnot ha hA, hnot hb hB⟩

theorem cluster_basis (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : IsCluster Q C) (hne : C.Nonempty) :
    ∃ B : Module.Basis (↥C) ℝ (Q.B →₀ ℝ), ∀ j, B j = HXRF.lam Q j := by
  classical
  have hi : LinearIndependent ℝ (fun j : ↥C => HXRF.lam Q j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let W := C.erase j.1
    have he : insert j.1 W = C := Finset.insert_erase j.2
    have hj : j.1 ∉ W := Finset.notMem_erase _ _
    have hjC : IsCluster Q (insert j.1 W) := by rwa [he]
    obtain ⟨r,_,hw,hn,_⟩ := wall_normal Q hj hj hjC hjC
    let f := F16.CoxeterMatrix.geometricForm Q.M r
    have hval := congrArg f hg
    rw [map_sum, map_zero, Finset.sum_eq_single j] at hval
    · simpa only [map_smul, smul_eq_mul, mul_eq_zero, f, hn, or_false] using hval
    · intro k _ hkj
      have hk : k.1 ∈ W := Finset.mem_erase.mpr ⟨fun e => hkj (Subtype.ext e), k.2⟩
      simp [f, hw _ hk]
    · simp
  obtain ⟨j,hj⟩ := hne
  letI : Nonempty (↥C) := ⟨⟨j,hj⟩⟩
  have hcard := wall_card Q (W := C.erase j) (Finset.notMem_erase j C) (by rwa [Finset.insert_erase hj])
  have hsize : Fintype.card (↥C) = Module.finrank ℝ (Q.B →₀ ℝ) := by
    simpa [Module.finrank_finsupp, Finset.card_erase_add_one hj] using hcard
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi hsize, fun j => by
    simp [basisOfLinearIndependentOfCardEqFinrank]⟩

theorem cluster_interpolant (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : IsCluster Q C) (hne : C.Nonempty) :
    ∃ L : ((Q.B →₀ ℝ) → ℝ) → ((Q.B →₀ ℝ) →ₗ[ℝ] ℝ),
      ∀ h w, w ∈ C → L h (HXRF.lam Q w) = h w := by
  obtain ⟨B,hB⟩ := cluster_basis Q C hC hne
  refine ⟨fun h => B.constr ℝ (fun j => h j), fun h w hw => ?_⟩
  rw [← hB ⟨w,hw⟩, Module.Basis.constr_basis]

theorem belt_smul (Q : CoxFactor) {z : ((Q.B →₀ ℝ) → ℝ) → ℝ}
    (hz : z ∈ AddSubmonoid.closure (beltRelations Q)) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ AddSubmonoid.closure (beltRelations Q) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using (AddSubmonoid.zero_mem (AddSubmonoid.closure (beltRelations Q)))
  induction hz using AddSubmonoid.closure_induction with
  | mem z h =>
    simpa using decompose_of_positive_sum Q ({()} : Finset Unit) (fun _ => t)
      (fun _ _ => ht) (fun _ => z) (fun _ _ => h)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact AddSubmonoid.add_mem _ hx hy

open Classical in
noncomputable def interpolate (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) :
    ((Q.B →₀ ℝ) → ℝ) → ((Q.B →₀ ℝ) →ₗ[ℝ] ℝ) :=
  if H : IsCluster Q C ∧ C.Nonempty then (cluster_interpolant Q C H.1 H.2).choose else 0

theorem interpolate_on (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : IsCluster Q C) (h : (Q.B →₀ ℝ) → ℝ)
    (w) (hw : w ∈ C) : interpolate Q C h (HXRF.lam Q w) = h w := by
  rw [interpolate,dif_pos ⟨hC,⟨w,hw⟩⟩]
  apply Exists.choose_spec (cluster_interpolant Q C hC ⟨w,hw⟩) h w hw

noncomputable def lamMap (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := HXRF.lam Q
  map_add' a b := (lam_iff Q _ _).mpr (by
    rw [map_add,map_add,add_sub_add_comm,(lam_iff Q a _).mp rfl,(lam_iff Q b _).mp rfl])
  map_smul' t a := (lam_iff Q _ _).mpr (by
    simp only [RingHom.id_apply, map_smul, ← smul_sub, (lam_iff Q a _).mp rfl])

open Classical in
noncomputable def linkRays (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) :=
  (aPos Q.cs).filter (fun x => x ∉ W ∧ insert x W ∈ gammaC Q.chi)

theorem cluster_of_card (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi)
    (hn : C.card = Fintype.card Q.B) : IsCluster Q C := by
  refine ⟨hC,fun D hD hCD => Finset.eq_of_subset_of_card_le hCD ?_⟩
  rw [hn]
  exact (F60.gamma_pure Q.cs Q.chi D hD).1

theorem two_complements (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ∈ gammaC Q.chi)
    (hn : W.card+1=Fintype.card Q.B) : (linkRays Q W).card ≤ 2 := by
  classical
  let A := linkRays Q W
  have hinj : Set.InjOn (fun x => insert x W) (↑A : Set _) := by
    intro x hx y hy he
    change insert x W = insert y W at he
    have hx' : x ∈ insert y W := he ▸ Finset.mem_insert_self x W
    rcases Finset.mem_insert.mp hx' with h | h
    · exact h
    · exact ((Finset.mem_filter.mp hx).2.1 h).elim
  have hsub : A.image (fun x => insert x W) ⊆ (gammaC Q.chi).filter (fun C => W ⊆ C ∧ C.card = Fintype.card Q.B) := by
    intro C h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,hnx,hCx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hCx,Finset.subset_insert _ _,by rw [Finset.card_insert_of_notMem hnx,hn]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  have eqn := F60.gamma_ridge2 Q.cs Q.chi _ hW hn
  calc _ ≤ _ := hcard
       _ = 2 := by
         convert eqn using 1
         apply congrArg Finset.card
         ext f
         simp only [Finset.mem_filter]

theorem same_colour_entry (Q : CoxFactor) {i j : Q.B} (hn : i ≠ j)
    (he : Q.chi.colour i = Q.chi.colour j) : Q.M i j = 2 := by
  let si := Q.cs.simple i
  let sj := Q.cs.simple j
  let ai : Q.B →₀ ℝ := simpleRoot i
  let aj : Q.B →₀ ℝ := simpleRoot j
  let B := F16.CoxeterMatrix.geometricForm Q.M
  have ref (k : Q.B) (x) : grp Q (Q.cs.simple k) x = x - (2 * B (simpleRoot k) x) • simpleRoot k :=
    F20.Glue.geometricRepresentation_simple_apply Q.cs k x
  have hii : grp Q si ai = -ai := by
    rw [ref,show B (simpleRoot i) ai = 1 from F20.Glue.geometricForm_simpleRoot_self i]
    simp [ai,two_smul]
  have hcomm : si * sj = sj * si := Q.chi.comm i j he
  have hv : grp Q si (grp Q sj ai) = -grp Q sj ai := by
    calc grp Q si (grp Q sj ai) = grp Q (si*sj) ai :=
            (DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) si sj) _).symm
         _ = grp Q sj (grp Q si ai) := by rw [hcomm]; exact DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) sj si) _
         _ = _ := by rw [hii,map_neg]
  let z := grp Q sj ai
  change grp Q (Q.cs.simple i) z = -z at hv
  rw [ref] at hv
  have hc := congrArg (fun x : Q.B →₀ ℝ => x j) hv
  change z j - (2 * B _ z) * (simpleRoot i) j = -(z j) at hc
  simp [simpleRoot,hn] at hc
  have hz : z j = 0 := by linarith
  change (grp Q (Q.cs.simple j) ai) j = 0 at hz
  rw [ref] at hz
  have horth : B aj ai = 0 := by simpa [aj,ai,simpleRoot,hn] using hz
  have hcos : Real.cos (Real.pi / (Q.M i j : ℝ)) = 0 := by
    have horth' : F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) (F20.simpleRoot j) = 0 :=
      (F20.Glue.geometricForm_comm _ _).trans horth
    simpa [F20.Glue.geometricForm_simpleRoot_simpleRoot] using horth'
  have hpos : 0 < Q.M i j := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    simp [hz] at hcos
  have hle : (1 : ℝ) ≤ Q.M i j := by exact_mod_cast hpos
  have harg := Real.arccos_cos (x := Real.pi / (Q.M i j : ℝ)) (by positivity)
    (div_le_self Real.pi_pos.le hle)
  rw [hcos,Real.arccos_zero] at harg
  have hne : (Q.M i j : ℝ) ≠ 0 := by positivity
  field_simp at harg
  exact_mod_cast harg

theorem linkRays_filter (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a : Q.B →₀ ℝ} :
    a ∈ linkRays Q W ↔ a ∉ W ∧ insert a W ∈ gammaC Q.chi := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
    Finset.mem_filter.mpr ⟨labels_in_ap Q h.2 (Finset.mem_insert_self _ _),h⟩⟩

theorem block_simple (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i = e) :
    grp Q (Q.chi.prod e) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [block_coord]
  by_cases hj : j = i
  · subst j
    rw [if_pos hi,show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 from
      F20.Glue.geometricForm_simpleRoot_self i]
    norm_num [simpleRoot]
  · by_cases hcol : Q.chi.colour j = e
    · have hM := same_colour_entry Q hj (hcol.trans hi.symm)
      have hg : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 := by
        change F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot j) (F20.simpleRoot i) = 0
        simp [F20.Glue.geometricForm_simpleRoot_simpleRoot,hM]
      rw [if_pos hcol,hg]
      simp [simpleRoot,Ne.symm hj]
    · simp [hcol,simpleRoot,Ne.symm hj]

noncomputable def edgeWeight (Q : CoxFactor) (i j : Q.B) : ℝ :=
  if i=j then 0 else -(2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j))

theorem edge_symm (Q : CoxFactor) (i j : Q.B) : edgeWeight Q i j = edgeWeight Q j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [edgeWeight,if_neg h,if_neg (Ne.symm h)]
    rw [show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) from F20.Glue.geometricForm_comm _ _]

theorem edge_same (Q : CoxFactor) {i j : Q.B} (hc : Q.chi.colour i = Q.chi.colour j) : edgeWeight Q i j = 0 := by
  unfold edgeWeight; split
  · rfl
  · rename_i h
    have hz : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) = 0 :=
      F19.Glue.geometricForm_simpleRoot_of_eq_two (same_colour_entry Q h hc)
    simp [hz]

theorem block_mesh_coord (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) (i : Q.B) (hi : Q.chi.colour i = e) :
    grp Q (Q.chi.prod e) x i + x i = ∑ j, edgeWeight Q i j * x j := by
  classical
  rw [block_coord,if_pos hi]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]; linarith
  | single j t =>
    rw [Finset.sum_eq_single j]
    · have h : Finsupp.single j t = t • (simpleRoot j : Q.B →₀ ℝ) := by simp [simpleRoot,Finsupp.smul_single]
      rw [Finsupp.single_eq_same,h,map_smul,smul_eq_mul,Finsupp.smul_apply,smul_eq_mul]
      by_cases he : i=j
      · subst j
        rw [show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 from F20.Glue.geometricForm_simpleRoot_self i]
        simp [edgeWeight,simpleRoot]; ring
      · simp [edgeWeight,he,simpleRoot,Ne.symm he]; ring
    · intro p hp hpj; simp [Ne.symm hpj]
    · simp

noncomputable def lamLinear (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := HXRF.lam Q
  map_add' a b := by
    apply (lam_iff Q _ _).mpr
    simp only [map_add]
    have ha := (lam_iff Q a _).mp rfl
    have hb := (lam_iff Q b _).mp rfl
    calc
      _ = (grp Q (Q.chi.prod false) (HXRF.lam Q a) - grp Q (Q.chi.prod true) (HXRF.lam Q a)) +
          (grp Q (Q.chi.prod false) (HXRF.lam Q b) - grp Q (Q.chi.prod true) (HXRF.lam Q b)) := by abel
      _ = _ := congrArg₂ (· + ·) ha hb
  map_smul' t a := by
    apply (lam_iff Q _ _).mpr
    rw [map_smul,map_smul,← smul_sub,(lam_iff Q a _).mp rfl]
    rfl

def meshRow (Q : CoxFactor) (a b : Q.B →₀ ℝ) (v : Q.B → (Q.B →₀ ℝ)) (d : Q.B → ℝ)
    (h : (Q.B →₀ ℝ) → ℝ) : ℝ := h a + h b - ∑ j, d j * h (v j)

theorem meshRow_mem (Q : CoxFactor) (a b : Q.B →₀ ℝ) (v : Q.B → (Q.B →₀ ℝ)) (d : Q.B → ℝ)
    (hv : Function.Injective v) (he : a+b = ∑ j, d j • v j) (l : ℕ) (hl : l ≤ Q.chi.order+1)
    (hc : ∀ j, 0 < d j → v j ∈ lev Q.chi l) : meshRow Q a b v d ∈ beltRelations Q := by
  classical
  let S := Finset.univ.image v
  let f (y : Q.B →₀ ℝ) : ℝ := if h : ∃ j, v j=y then d h.choose else 0
  have hf (j) : f (v j)=d j := by
    dsimp only [f]
    rw [dif_pos ⟨j,rfl⟩]
    congr 1
    apply hv
    exact (show ∃ t, v t=v j from ⟨j,rfl⟩).choose_spec
  have him := congrArg (lamLinear Q) he
  simp only [map_add,map_sum,map_smul] at him
  refine ⟨a,b,S,1,1,f,l,zero_lt_one,zero_lt_one,hl,?_,?_,?_⟩
  · simp only [one_smul,S,Finset.sum_image hv.injOn,hf]
    exact him
  · rintro z hz hpos
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact hc j (hf j ▸ hpos)
  · funext h
    simp [wallForm,meshRow,S,Finset.sum_image hv.injOn,hf]

theorem wall_sub_linear (Q : CoxFactor) (a b : Q.B →₀ ℝ) (V : Finset (Q.B →₀ ℝ)) (t u : ℝ)
    (d : (Q.B →₀ ℝ) → ℝ) (he : t • a + u • b = ∑ x ∈ V, d x • x)
    (h : (Q.B →₀ ℝ) → ℝ) (L : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) :
    wallForm Q a b V t u d (fun x => h x-L x) = wallForm Q a b V t u d h := by
  have H := congrArg L he
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at H
  simp only [wallForm,mul_sub,Finset.sum_sub_distrib]
  linarith only [H]

theorem simple_injective (Q : CoxFactor) : Function.Injective (simpleRoot : Q.B → (Q.B →₀ ℝ)) := by
  intro i j h
  by_contra hn
  have eq := congrArg (fun z : Q.B →₀ ℝ => z i) h
  simp [simpleRoot,Ne.symm hn] at eq

theorem mesh_identity (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ e) :
    -simpleRoot i + grp Q (Q.chi.prod e) (simpleRoot i) = ∑ j, edgeWeight Q i j • simpleRoot j := by
  ext j
  have hr : (∑ m : Q.B, edgeWeight Q i m • (simpleRoot m : Q.B →₀ ℝ)) j = edgeWeight Q i j := by
    change (Finsupp.applyAddHom j) _ = _
    simp only [map_sum]
    rw [Finset.sum_eq_single j]
    · simp [simpleRoot]
    · intro m _ h; simp [simpleRoot,h]
    · simp
  rw [hr,Finsupp.add_apply,Finsupp.neg_apply,block_coord]
  by_cases hj : Q.chi.colour j = e
  · have hne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
    rw [if_pos hj,edge_symm]
    simp [edgeWeight,simpleRoot,Ne.symm hne,hne]
  · have he : Q.chi.colour i = Q.chi.colour j := by
      cases e <;> cases hh : Q.chi.colour i <;> cases hh' : Q.chi.colour j <;> simp_all
    rw [if_neg hj,edge_same Q he,neg_add_cancel]

/-- The colour of the active simple reflections alternates along the belt. -/
def beltColour : ℕ → Bool
  | 0 => false
  | t+1 => !(beltColour t)

noncomputable def beltChart (Q : CoxFactor) : ℕ → Q.G
  | 0 => Q.chi.prod false
  | t+1 => beltChart Q t * Q.chi.prod (beltColour t)

noncomputable def beltRoot (Q : CoxFactor) (t : ℕ) (j : Q.B) :=
  grp Q (beltChart Q t) (simpleRoot j)

theorem geom_mul (Q : CoxFactor) (g h : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (g*h) x = grp Q g (grp Q h x) := DFunLike.congr_fun (map_mul _ g h) x

theorem beltColour_two (t : ℕ) : beltColour (t+2) = beltColour t := by simp [beltColour]

theorem beltChart_two (Q : CoxFactor) (t : ℕ) :
    beltChart Q (t+2) = (Q.chi.prod true * Q.chi.prod false) * beltChart Q t := by
  induction t with
  | zero =>
    have h := F20.Glue.prod_mul_self Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ false
    change Q.chi.prod false * Q.chi.prod false = 1 at h
    change Q.chi.prod false * Q.chi.prod false * Q.chi.prod true = Q.chi.prod true * Q.chi.prod false * Q.chi.prod false
    rw [h,one_mul,mul_assoc,h,mul_one]
  | succ t ih =>
    change beltChart Q (t+2) * Q.chi.prod (beltColour (t+2)) = _ * (beltChart Q t * Q.chi.prod (beltColour t))
    rw [ih,beltColour_two,mul_assoc]

theorem belt_level (Q : CoxFactor) (t : ℕ) (ht : t ≤ Q.chi.order+1) :
    lev Q.chi t = beltRoot Q t '' {i | Q.chi.colour i = beltColour t} := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hb : t ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl
      · ext a
        change a ∈ (Rphi Q.chi)^[0] '' {z | ∃ i, Q.chi.colour i=false ∧ z = -simpleRoot i} ↔ _
        rw [Function.iterate_zero,Set.image_id]
        constructor
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,block_simple Q false i hi⟩
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,block_simple Q false i hi⟩
      · have h := F20.Glue.prod_mul_self Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ false
        change Q.chi.prod false * Q.chi.prod false = 1 at h
        ext a
        change a ∈ (Rphi Q.chi)^[0] '' {z | ∃ i, Q.chi.colour i=true ∧ z=simpleRoot i} ↔ _
        rw [Function.iterate_zero,Set.image_id]
        have he (i : Q.B) : beltRoot Q 1 i = simpleRoot i := by simp [beltRoot,beltChart,beltColour,h,grp]
        constructor
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,he i⟩
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,he i⟩
    · let m := t-2
      have hm : m+2=t := by dsimp [m]; omega
      obtain ⟨hB,hW,_⟩ := F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)
      have h1 := hW m (by omega)
      have h2 := hB (Q.chi.order-m) (by omega) (by omega)
      have heq : Q.chi.order+2-(Q.chi.order-m)=t := by omega
      rw [heq,← h1,Set.image_image] at h2
      rw [← h2,ih m (by omega) (by omega),Set.image_image,← hm,beltColour_two]
      apply Set.image_congr
      intro i hi
      change grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (beltRoot Q m i)) = _
      rw [← geom_mul]
      change _ = grp Q (beltChart Q (m+2)) _
      rw [beltChart_two,geom_mul Q _ (beltChart Q m)]
      rfl

theorem belt_root_inj (Q : CoxFactor) (t : ℕ) : Function.Injective (beltRoot Q t) :=
  (Representation.apply_bijective (F16.CoxeterSystem.geometricRepresentation Q.cs) _).1.comp (simple_injective Q)

theorem belt_mesh (Q : CoxFactor) (t : ℕ) {i : Q.B} (hi : Q.chi.colour i = beltColour t) :
    beltRoot Q t i + beltRoot Q (t+2) i = ∑ j, edgeWeight Q i j • beltRoot Q (t+1) j := by
  have hn : Q.chi.colour i ≠ beltColour (t+1) := by simp [beltColour,hi]
  have h := congrArg (grp Q (beltChart Q (t+1))) (mesh_identity Q (beltColour (t+1)) i hn)
  simp only [map_add,map_neg,map_sum,map_smul] at h
  have hi' : grp Q (beltChart Q (t+1)) (simpleRoot i) = -beltRoot Q t i := by
    rw [beltChart,geom_mul,block_simple Q _ i hi,map_neg]; rfl
  rw [hi',neg_neg] at h
  simpa only [beltRoot,show beltChart Q (t+2) = beltChart Q (t+1) * Q.chi.prod (beltColour (t+1)) from rfl,geom_mul] using h

theorem belt_mesh_mem (Q : CoxFactor) (t : ℕ) (ht : t ≤ Q.chi.order) {i : Q.B}
    (hi : Q.chi.colour i = beltColour t) :
    meshRow Q (beltRoot Q t i) (beltRoot Q (t+2) i) (beltRoot Q (t+1)) (edgeWeight Q i) ∈ beltRelations Q := by
  apply meshRow_mem Q _ _ _ _ (belt_root_inj Q _) (belt_mesh Q t hi) (t+1) (by omega)
  intro j h
  rw [belt_level Q _ (by omega)]
  refine ⟨j,?_,rfl⟩
  change Q.chi.colour j = !(beltColour t)
  have hn : Q.chi.colour i ≠ Q.chi.colour j := fun hh => h.ne' (edge_same Q hh)
  cases h1 : beltColour t <;> cases h2 : Q.chi.colour j <;> simp_all

/-- Ordered product of the level reflections of the common face strictly before `t`. -/
noncomputable def ridgePrefix (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) : ℕ → Q.G
  | 0 => 1
  | t+1 => F48.levProd Q.chi W t * ridgePrefix Q W t

theorem prefix_full (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) :
    ridgePrefix Q W (Q.chi.order+2) = F48.jvProd Q.chi W := by
  have H (n : ℕ) : ridgePrefix Q W n = ((List.range n).reverse.map (F48.levProd Q.chi W)).prod := by
    induction n with
    | zero => simp [ridgePrefix]
    | succ n ih => simp [ridgePrefix,List.range_succ,ih]
  exact H _

theorem full_cluster_iff (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ⊆ aPos Q.cs)
    (hc : C.card = Fintype.card Q.B) :
    IsCluster Q C ↔ ridgePrefix Q C (Q.chi.order+2) = Q.chi.prod true * Q.chi.prod false := by
  classical
  rw [prefix_full]
  have hG := F48.gammaJV_eq Q.cs Q.irr Q.chi (F44.levels_L1 Q) (F49.compat_c1 Q.cs Q.chi)
  have hn := (F48.ncc Q.cs Q.chi).1
  constructor
  · intro h
    have H := h.1
    rw [← hG] at H
    obtain ⟨_,ha,hl⟩ := Finset.mem_filter.mp H
    have hs := (F48.RlApi.reflLength_eq_zero_iff Q.cs _).mp (show F48.reflLength Q.cs
      ((F48.jvProd Q.chi C)⁻¹*(Q.chi.prod true*Q.chi.prod false))=0 by
      change _ + _ = _ at ha
      omega)
    exact inv_mul_eq_one.mp hs
  · intro he
    apply cluster_of_card Q (C := C) _ hc
    rw [← hG]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr hC,?_,he ▸ (hn.trans hc.symm)⟩
    rw [he]
    change _ + F48.reflLength Q.cs (_⁻¹*_) = _
    rw [inv_mul_cancel,F48.RlApi.reflLength_one,add_zero]

theorem reflection_at (Q : CoxFactor) (g : Q.G) (i : Q.B) :
    rootRefl Q.cs (grp Q g (simpleRoot i)) = g * Q.cs.simple i * g⁻¹ := by
  change rootRefl Q.cs (F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.simpleRoot i)) = _
  rw [F48.RootApi.rootRefl_conj Q.cs (show F16.simpleRoot i ∈ roots Q.cs from F19.Glue.simpleRoot_mem_roots Q.cs i),F48.RootApi.rootRefl_simpleRoot]

theorem level_unique (Q : CoxFactor) {t n : ℕ} (ht : t ≤ Q.chi.order+1) (hn : n ≤ Q.chi.order+1)
    {x : Q.B →₀ ℝ} (hxt : x ∈ lev Q.chi t) (hxn : x ∈ lev Q.chi n) : t=n := by
  have H := F44.levels_L1 Q
  exact (H.2.1 _ (H.1 _ ht hxt)).unique ⟨ht,hxt⟩ ⟨hn,hxn⟩

theorem toList_product {α G : Type*} [Monoid G] (S : Finset α) (f : α → G)
    (hc : (S : Set α).Pairwise (Function.onFun Commute f)) :
    (S.toList.map f).prod = S.noncommProd f hc := by
  have key : ∀ (X : Multiset G) (l : List G) (hX : X = (l : Multiset G))
      (comm : {x | x ∈ X}.Pairwise Commute), X.noncommProd comm = l.prod := by
    intro X l hX comm
    subst hX
    exact Multiset.noncommProd_coe l comm
  unfold Finset.noncommProd
  exact (key _ _ (by rw [← Multiset.map_coe,Finset.coe_toList]) _).symm

open Classical in
theorem level_insert (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) {a : Q.B →₀ ℝ} (ha : a ∉ W)
    (t : ℕ) (ht : t ≤ Q.chi.order+1) :
    F48.levProd Q.chi (insert a W) t =
      (if a ∈ lev Q.chi t then rootRefl Q.cs a else 1) * F48.levProd Q.chi W t := by
  classical
  by_cases h : a ∈ lev Q.chi t
  · rw [if_pos h]
    let S := W.filter (fun b => b ∈ lev Q.chi t)
    have hs : a ∉ S := fun hh => ha (Finset.mem_filter.mp hh).1
    have eqn : (insert a W).filter (fun b => b ∈ lev Q.chi t) = insert a S := by simp [S,Finset.filter_insert,h]
    have comm : ((insert a S : Finset _) : Set _).Pairwise (Function.onFun Commute (rootRefl Q.cs)) := by
      have mem : ∀ b ∈ insert a S, b ∈ lev Q.chi t := by
        intro b hb; rcases Finset.mem_insert.mp hb with rfl|hh; exact h; exact (Finset.mem_filter.mp hh).2
      intro x hx y hy _
      exact (F48.levc Q.cs Q.chi (F44.levels_L1 Q) t ht _ _ (mem _ hx) (mem _ hy)).2
    unfold F48.levProd
    rw [eqn,toList_product _ _ comm,Finset.noncommProd_insert_of_notMem _ _ _ _ hs]
    congr 1
    exact (toList_product S _ _).symm
  · simp [F48.levProd,h,Finset.filter_insert]

theorem level_commutes (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (ht : t ≤ Q.chi.order+1)
    {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi t) : Commute (rootRefl Q.cs a) (F48.levProd Q.chi W t) := by
  classical
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact (F48.levc Q.cs Q.chi (F44.levels_L1 Q) t ht _ _ ha (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2).2

noncomputable def insertionRefl (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (x : Q.B →₀ ℝ) :=
  (ridgePrefix Q W t)⁻¹ * rootRefl Q.cs x * ridgePrefix Q W t

theorem prefix_insert (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a : Q.B →₀ ℝ) (ha : a ∉ W)
    (t : ℕ) (ht : t ≤ Q.chi.order+1) (hL : a ∈ lev Q.chi t) (n : ℕ) (hn : n ≤ Q.chi.order+2) :
    ridgePrefix Q (insert a W) n = ridgePrefix Q W n * (if t<n then insertionRefl Q W t a else 1) := by
  classical
  induction n with
  | zero => simp [ridgePrefix]
  | succ n ih =>
    have lim : n ≤ Q.chi.order+1 := by omega
    rw [ridgePrefix,ridgePrefix,level_insert Q W ha n lim,ih (by omega)]
    by_cases hit : a ∈ lev Q.chi n
    · obtain rfl := level_unique Q ht lim hL hit
      rw [if_pos hit,if_neg (lt_irrefl _),if_pos (Nat.lt_succ_self _),mul_one]
      rw [(level_commutes Q W t ht hL).eq]
      unfold insertionRefl
      group
    · have ne : t ≠ n := fun eq => hit (eq ▸ hL)
      rw [if_neg hit,one_mul,mul_assoc]
      by_cases h : t<n
      · simp [h,show t<n+1 by omega]
      · simp [h,show ¬ t<n+1 by omega]

theorem insertion_cluster (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ⊆ aPos Q.cs)
    (hn : W.card+1=Fintype.card Q.B) {a : Q.B →₀ ℝ} (ha : a ∉ W) (t : ℕ)
    (ht : t ≤ Q.chi.order+1) (hL : a ∈ lev Q.chi t) :
    IsCluster Q (insert a W) ↔ ridgePrefix Q W (Q.chi.order+2) * insertionRefl Q W t a =
      Q.chi.prod true * Q.chi.prod false := by
  rw [full_cluster_iff Q _ (Finset.insert_subset ((F44.levels_L1 Q).1 _ ht hL) hW)
    (by rw [Finset.card_insert_of_notMem ha]; exact hn),prefix_insert Q W a ha t ht hL _ le_rfl,if_pos (by omega)]

theorem complement_unique (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hab : a≠b) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    {x : Q.B →₀ ℝ} (hx : x ∉ W) (hX : IsCluster Q (insert x W)) : x=a ∨ x=b := by
  classical
  have mem {v} (hv : v ∉ W) (hc : IsCluster Q (insert v W)) : v ∈ linkRays Q W :=
    (linkRays_filter Q).mpr ⟨hv,hc.1⟩
  have hW := (F16.gammaC_isComplex Q.cs Q.chi).2 _ hA.1 _ (Finset.subset_insert _ _)
  have ht := two_complements Q W hW (wall_card Q ha hA)
  have hsub : ({a,b} : Finset _) ⊆ linkRays Q W := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact mem ha hA
    · exact (Finset.mem_singleton.mp hv) ▸ mem hb hB
  have eqn := Finset.eq_of_subset_of_card_le hsub (by simpa [hab] using ht)
  simpa only [← eqn,Finset.mem_insert,Finset.mem_singleton] using mem hx hX

noncomputable def advance (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) :=
  (beltChart Q (t+1))⁻¹ * F48.levProd Q.chi W t * beltChart Q t

theorem simple_acts (Q : CoxFactor) (k : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple k) x = x -
      (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) x) • simpleRoot k :=
  F20.Glue.geometricRepresentation_simple_apply Q.cs k x

theorem off_simple (Q : CoxFactor) {k j : Q.B} (hne : k ≠ j) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple k) x j = x j := by simp [simple_acts,simpleRoot,hne]

theorem block_at_simple (Q : CoxFactor) (e : Bool) (j : Q.B) (hj : Q.chi.colour j=e) (x : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod e) x j = grp Q (Q.cs.simple j) x j := by
  rw [block_coord,if_pos hj,simple_acts]; simp [simpleRoot]

theorem block_after_simple (Q : CoxFactor) (e : Bool) (k : Q.B) (hk : Q.chi.colour k=e)
    (x : Q.B →₀ ℝ) (j : Q.B) :
    grp Q (Q.chi.prod e) (grp Q (Q.cs.simple k) x) j =
      if k=j then x j else grp Q (Q.chi.prod e) x j := by
  by_cases he : k=j
  · subst j
    rw [if_pos rfl,block_at_simple Q e k hk,← geom_mul]
    simp [grp]
  · rw [if_neg he]
    by_cases hj : Q.chi.colour j=e
    · rw [block_at_simple Q e j hj,← geom_mul,(Q.chi.comm j k (hj.trans hk.symm)).eq,
        geom_mul,off_simple Q he,← block_at_simple Q e j hj]
    · simp only [block_coord,if_neg hj,off_simple Q he]

theorem advance_coord (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (ht : t ≤ Q.chi.order+1)
    (x : Q.B →₀ ℝ) (j : Q.B) :
    grp Q (advance Q W t) x j =
      if Q.chi.colour j = beltColour t ∧ beltRoot Q t j ∉ W then grp Q (Q.chi.prod (beltColour t)) x j else x j := by
  classical
  induction W using Finset.induction_on generalizing x with
  | empty =>
    have self : (Q.chi.prod (beltColour t))⁻¹ = Q.chi.prod (beltColour t) :=
      inv_eq_of_mul_eq_one_left (F20.Glue.prod_mul_self Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ _)
    have eq : advance Q ∅ t = Q.chi.prod (beltColour t) := by
      simp [advance,F48.levProd,beltChart,self]
    rw [eq]
    by_cases hj : Q.chi.colour j = beltColour t
    · simp [hj]
    · simp [hj,block_coord]
  | insert y W hy ih =>
    by_cases hit : y ∈ lev Q.chi t
    · obtain ⟨k,hk,rfl⟩ := (belt_level Q t ht) ▸ hit
      change Q.chi.colour k = beltColour t at hk
      have eq : advance Q (insert (beltRoot Q t k) W) t = advance Q W t * Q.cs.simple k := by
        unfold advance
        rw [level_insert Q W hy t ht,if_pos hit,
          (level_commutes Q W t ht hit).eq]
        change _ * (F48.levProd Q.chi W t * rootRefl Q.cs (grp Q (beltChart Q t) (simpleRoot k))) * _ = _
        rw [reflection_at]; group
      rw [eq,geom_mul,ih]
      by_cases hkj : k=j
      · subst j
        simp [hk,hy,block_after_simple Q _ k hk]
      · have hn : beltRoot Q t j ≠ beltRoot Q t k := fun h => hkj ((belt_root_inj Q t h).symm)
        simp only [Finset.mem_insert,hn,false_or,block_after_simple Q _ k hk,if_neg hkj,off_simple Q hkj]
    · have eq : advance Q (insert y W) t = advance Q W t := by simp [advance,level_insert Q W hy t ht,hit]
      rw [eq,ih]
      by_cases hj : Q.chi.colour j = beltColour t
      · have hne : beltRoot Q t j ≠ y := fun h => hit (h ▸ ((belt_level Q t ht).symm ▸ Set.mem_image_of_mem _ hj))
        simp [hj,hne]
      · simp [hj]

noncomputable def rootChart (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (t : ℕ) :=
  (beltChart Q t)⁻¹ * ridgePrefix Q W t * (ridgePrefix Q W A)⁻¹ * beltChart Q A

/-- Root of the first exchanged reflection in the current simple-root coordinates. -/
noncomputable def tracked (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) :=
  -grp Q (rootChart Q W A t) (simpleRoot i)

theorem tracked_start (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) :
    tracked Q W A i A = -simpleRoot i := by
  have h : rootChart Q W A A=1 := by unfold rootChart; group
  simp [tracked,h,grp]

theorem tracked_step (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) :
    tracked Q W A i (t+1) = grp Q (advance Q W t) (tracked Q W A i t) := by
  have h : rootChart Q W A (t+1) = advance Q W t * rootChart Q W A t := by
    unfold rootChart advance; rw [ridgePrefix]; group
  simp [tracked,h,geom_mul]

theorem tracked_root (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) :
    tracked Q W A i t ∈ roots Q.cs := by
  exact F19.Glue.neg_mem_roots_of Q.cs (rootChart Q W A t) i

theorem tracked_reflection (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) (j : Q.B) :
    insertionRefl Q W t (beltRoot Q t j) = insertionRefl Q W A (beltRoot Q A i) ↔
      rootRefl Q.cs (tracked Q W A i t) = Q.cs.simple j := by
  unfold insertionRefl beltRoot tracked
  rw [reflection_at,reflection_at,F48.RootApi.rootRefl_neg Q.cs (show grp Q (rootChart Q W A t)
    (simpleRoot i) ∈ roots Q.cs from ⟨_,i,rfl⟩),reflection_at]
  unfold rootChart
  constructor <;> intro h
  · calc
      _ = (beltChart Q t)⁻¹ * ridgePrefix Q W t *
        ((ridgePrefix Q W A)⁻¹ * (beltChart Q A * Q.cs.simple i * (beltChart Q A)⁻¹) * ridgePrefix Q W A) *
          (ridgePrefix Q W t)⁻¹ * beltChart Q t := by group
      _ = _ := by rw [← h]; group
  · calc
      _ = (ridgePrefix Q W t)⁻¹ * beltChart Q t *
        (((beltChart Q t)⁻¹ * ridgePrefix Q W t * (ridgePrefix Q W A)⁻¹ * beltChart Q A) *
          Q.cs.simple i * ((beltChart Q t)⁻¹ * ridgePrefix Q W t * (ridgePrefix Q W A)⁻¹ * beltChart Q A)⁻¹) *
        (beltChart Q t)⁻¹ * ridgePrefix Q W t := by rw [h]; group
      _ = _ := by group

theorem current_mem (Q : CoxFactor) {t : ℕ} (ht : t ≤ Q.chi.order+1) {j : Q.B}
    (hj : Q.chi.colour j=beltColour t) : beltRoot Q t j ∈ lev Q.chi t := by
  rw [belt_level Q t ht]; exact ⟨j,hj,rfl⟩

theorem positive_simple' (Q : CoxFactor) (i : Q.B) : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := by
  intro j
  simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num

/-- A sign change in the interior would give a third complement to the common face. -/
theorem tracked_positive (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A B : ℕ) (i k : Q.B)
    (hAB : A ≤ B) (hB : B ≤ Q.chi.order+1) (hi : Q.chi.colour i=beltColour A) (hk : Q.chi.colour k=beltColour B)
    (ha : beltRoot Q A i ∉ W) (hb : beltRoot Q B k ∉ W) (hab : beltRoot Q A i ≠ beltRoot Q B k)
    (hCa : IsCluster Q (insert (beltRoot Q A i) W)) (hCb : IsCluster Q (insert (beltRoot Q B k) W)) :
    A < B ∧ (∀ t, A<t → t ≤ B → IsNonneg (tracked Q W A i t)) ∧ tracked Q W A i B = simpleRoot k := by
  classical
  let Z := tracked Q W A i
  have hA : A ≤ Q.chi.order+1 := le_trans hAB hB
  have wa : W ⊆ aPos Q.cs := fun _ h => labels_in_ap Q hCa.1 (Finset.mem_insert_of_mem h)
  have hn := wall_card Q ha hCa
  have ha' := (insertion_cluster Q W wa hn ha A hA (current_mem Q hA hi)).mp hCa
  have equiv (t : ℕ) (ht : t ≤ Q.chi.order+1) (j : Q.B) (hj : Q.chi.colour j=beltColour t)
      (hnj : beltRoot Q t j ∉ W) :
      IsCluster Q (insert (beltRoot Q t j) W) ↔ rootRefl Q.cs (Z t) = Q.cs.simple j := by
    rw [insertion_cluster Q W wa hn hnj t ht (current_mem Q ht hj),← ha',
      mul_right_inj,tracked_reflection]
  have eqb := (equiv B hB k hk hb).mp hCb
  have ends : Z B = simpleRoot k ∨ Z B = -simpleRoot k :=
    F48.RootApi.rootRefl_inj Q.cs (tracked_root Q W A i B) (F19.Glue.simpleRoot_mem_roots Q.cs k)
      (eqb.trans (F48.RootApi.rootRefl_simpleRoot Q.cs k).symm)
  have hlt : A<B := by
    apply lt_of_le_of_ne hAB
    rintro rfl
    rw [show Z A = -simpleRoot i from tracked_start Q W A i] at ends
    rcases ends with h|h
    · have hv := congrArg (fun x : Q.B →₀ ℝ => x i) h
      by_cases eq : k=i <;> norm_num [simpleRoot,eq] at hv
    · exact hab (congrArg (beltRoot Q A) (simple_injective Q (neg_inj.mp h)))
  have hpos (t : ℕ) (ha' : A<t) (hb' : t ≤ B) : IsNonneg (Z t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have ht : t ≤ Q.chi.order+1 := by omega
      have step : ∀ j, Z (t+1) j =
        if Q.chi.colour j=beltColour t ∧ beltRoot Q t j ∉ W then grp Q (Q.chi.prod (beltColour t)) (Z t) j else Z t j := by
        intro j; rw [show Z (t+1) = _ from tracked_step Q W A i t,advance_coord Q W t ht]
      by_cases hstart : A=t
      · subst t
        have H : Z A = -simpleRoot i := tracked_start Q W A i
        intro j
        rw [step,H,map_neg,block_simple Q _ i hi]
        by_cases hji : j=i
        · subst j; simp [hi,ha,simpleRoot]
        · simp [simpleRoot,Ne.symm hji]
      · have prev := ih (by omega) (by omega)
        rcases root_sign Q (Z (t+1)) (tracked_root Q W A i _) with h|h
        · exact h
        exfalso
        have supp (j) (hj : Z t j ≠ 0) : Q.chi.colour j=beltColour t ∧ beltRoot Q t j ∉ W := by
          by_contra miss
          have hn := h j
          rw [Finsupp.neg_apply,step,if_neg miss] at hn
          exact hj (by linarith [prev j])
        obtain ⟨j,hj|hj⟩ := F19.supp_c Q.cs _ (tracked_root Q W A i t) (by
          intro p q hp hq hpq
          have eqcol := (supp p hp).1.trans (supp q hq).1.symm
          have edge := F19.Glue.coxeterGraph_adj_iff.mp hpq
          exact edge.2 (same_colour_entry Q edge.1 eqcol))
        · change Z t = simpleRoot j at hj
          have hZ : Z t j ≠0 := by rw [hj]; simp [simpleRoot]
          obtain ⟨hc,hnj⟩ := supp _ hZ
          have hC := (equiv t ht j hc hnj).mpr (by rw [hj]; exact F48.RootApi.rootRefl_simpleRoot Q.cs j)
          rcases complement_unique Q W ha hb hab hCa hCb hnj hC with eq|eq
          · exact hstart (level_unique Q hA ht (current_mem Q hA hi) (eq ▸ current_mem Q ht hc))
          · have hBt := level_unique Q hB ht (current_mem Q hB hk) (eq ▸ current_mem Q ht hc)
            omega
        · change Z t = -simpleRoot j at hj
          have neg := prev j
          change Z t j ≥ 0 at neg
          rw [hj] at neg
          norm_num [simpleRoot] at neg
  refine ⟨hlt,hpos,ends.resolve_right ?_⟩
  intro bad
  have h := hpos B hlt le_rfl k
  change 0 ≤ Z B k at h
  rw [bad] at h
  norm_num [simpleRoot] at h

def band (Q : CoxFactor) (e : Bool) : Finset Q.B := Finset.univ.filter (fun j => Q.chi.colour j=e)

theorem mem_band (Q : CoxFactor) {e : Bool} {j : Q.B} : j ∈ band Q e ↔ Q.chi.colour j=e := by simp [band]

noncomputable def neighbourSum (Q : CoxFactor) (x : Q.B →₀ ℝ) (j : Q.B) := ∑ i, edgeWeight Q j i*x i

theorem sum_opposite (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i=e) (f : Q.B → ℝ) :
    (∑ j, edgeWeight Q i j*f j) = ∑ j ∈ band Q (!e), edgeWeight Q i j*f j := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ h
  have hn : Q.chi.colour j ≠ !e := fun h' => h ((mem_band Q).mpr h')
  have hc : Q.chi.colour i = Q.chi.colour j := by
    cases e <;> cases hj : Q.chi.colour j <;> simp_all
  rw [edge_same Q hc,zero_mul]

theorem sum_neighbours (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) (f : Q.B → ℝ) :
    (∑ i ∈ band Q e, x i*(∑ j,edgeWeight Q i j*f j)) =
      ∑ j ∈ band Q (!e), neighbourSum Q x j*f j := by
  calc
    _ = ∑ i ∈ band Q e, ∑ j ∈ band Q (!e), x i*(edgeWeight Q i j*f j) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [sum_opposite Q e i ((mem_band Q).mp hi),Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [neighbourSum,sum_opposite Q (!e) j ((mem_band Q).mp hj),Bool.not_not,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [edge_symm Q i j]; ring

noncomputable def potential (Q : CoxFactor) (t : ℕ) (x : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) :=
  (∑ i ∈ band Q (beltColour t), (neighbourSum Q x i - x i)*h (beltRoot Q t i)) -
    ∑ j ∈ band Q (!(beltColour t)), x j*h (beltRoot Q (t+1) j)

noncomputable def meshCost (Q : CoxFactor) (t : ℕ) (x : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) :=
  ∑ i ∈ band Q (beltColour t), x i*meshRow Q (beltRoot Q t i) (beltRoot Q (t+2) i)
    (beltRoot Q (t+1)) (edgeWeight Q i) h

noncomputable def charge (Q : CoxFactor) (t : ℕ) (x y : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) :=
  ∑ i ∈ band Q (beltColour t), (y i+x i-neighbourSum Q x i)*h (beltRoot Q t i)

theorem cost_identity (Q : CoxFactor) (t : ℕ) (x y : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ)
    (hoff : ∀ j, Q.chi.colour j ≠ beltColour t → y j = x j) :
    meshCost Q t y h = potential Q t x h - potential Q (t+1) y h + charge Q t x y h := by
  let e := beltColour t
  have ho : (∑ j ∈ band Q (!e), y j*h (beltRoot Q (t+1) j)) = ∑ j ∈ band Q (!e), x j*h (beltRoot Q (t+1) j) := by
    apply Finset.sum_congr rfl; intro j hj
    rw [hoff j (by have hh := (mem_band Q).mp hj; simp [hh,e])]
  unfold meshCost potential charge meshRow
  simp only [show beltColour (t+1) = !e from rfl,show beltColour t = e from rfl,Bool.not_not,
    mul_sub,mul_add,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [sum_neighbours Q e y (fun j => h (beltRoot Q (t+1) j)),ho]
  abel

theorem meshCost_mem (Q : CoxFactor) (t : ℕ) (ht : t ≤ Q.chi.order) (x : Q.B →₀ ℝ) (hx : IsNonneg x) :
    meshCost Q t x ∈ AddSubmonoid.closure (beltRelations Q) := by
  let T (i : Q.B) := meshRow Q (beltRoot Q t i) (beltRoot Q (t+2) i) (beltRoot Q (t+1)) (edgeWeight Q i)
  have H : (∑ i ∈ band Q (beltColour t), x i • T i) ∈ AddSubmonoid.closure (beltRelations Q) := by
    apply AddSubmonoid.sum_mem
    intro i hi
    exact belt_smul Q (AddSubmonoid.subset_closure (belt_mesh_mem Q t ht ((mem_band Q).mp hi))) (hx i)
  have eqn : meshCost Q t x = ∑ i ∈ band Q (beltColour t), x i • T i := by
    funext h
    simp only [meshCost,T,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact eqn.symm ▸ H

theorem charge_interior (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (ht : t ≤ Q.chi.order+1)
    (x : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) (hW : ∀ y ∈ W, h y=0) :
    charge Q t x (grp Q (advance Q W t) x) h = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have he := (mem_band Q).mp hi
  by_cases hw : beltRoot Q t i ∈ W
  · rw [hW _ hw,mul_zero]
  · rw [advance_coord Q W t ht,if_pos ⟨he,hw⟩,block_mesh_coord Q _ x _ he]
    simp [neighbourSum]

theorem zero_potential (Q : CoxFactor) (t : ℕ) (h : (Q.B →₀ ℝ) → ℝ) : potential Q t 0 h = 0 := by
  simp [potential,neighbourSum]

theorem zero_cost (Q : CoxFactor) (t : ℕ) : meshCost Q t 0 = 0 := by
  funext h; simp [meshCost]

theorem single_charge_start (Q : CoxFactor) (t : ℕ) (i : Q.B) (hi : Q.chi.colour i=beltColour t) (h : (Q.B →₀ ℝ) → ℝ) :
    charge Q t 0 (simpleRoot i) h = h (beltRoot Q t i) := by
  unfold charge
  rw [Finset.sum_eq_single i]
  · simp [simpleRoot,neighbourSum]
  · intro j _ hj; simp [simpleRoot,neighbourSum,Ne.symm hj]
  · exact fun hn => False.elim (hn ((mem_band Q).mpr hi))

theorem single_charge_end (Q : CoxFactor) (t : ℕ) (i : Q.B) (hi : Q.chi.colour i=beltColour t) (h : (Q.B →₀ ℝ) → ℝ) :
    charge Q t (simpleRoot i) 0 h = h (beltRoot Q t i) := by
  have hn (j) (hj : j ∈ band Q (beltColour t)) : neighbourSum Q (simpleRoot i) j=0 := by
    rw [neighbourSum,Finset.sum_eq_single i,edge_same Q (((mem_band Q).mp hj).trans hi.symm),zero_mul]
    · intro m _ hm; simp [simpleRoot,Ne.symm hm]
    · simp
  unfold charge
  rw [Finset.sum_eq_single i]
  · rw [hn i ((mem_band Q).mpr hi)]; simp [simpleRoot]
  · intro j hj hji; rw [hn j hj]; simp [simpleRoot,Ne.symm hji]
  · exact fun h => False.elim (h ((mem_band Q).mpr hi))

theorem tracked_first (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B)
    (hA : A ≤ Q.chi.order+1) (hi : Q.chi.colour i = beltColour A) (ha : beltRoot Q A i ∉ W) :
    tracked Q W A i (A+1) = simpleRoot i := by
  ext j
  rw [tracked_step,tracked_start,advance_coord Q W A hA,map_neg,block_simple Q _ i hi,neg_neg]
  by_cases eq : i=j
  · subst j; rw [if_pos ⟨hi,ha⟩]
  · simp [simpleRoot,eq]

/-- The nonnegative mesh coefficients telescope to the endpoint values on functions vanishing on the ridge. -/
theorem cost_between (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A B : ℕ) (i k : Q.B)
    (hAB : A<B) (hB : B ≤ Q.chi.order+1) (hi : Q.chi.colour i=beltColour A) (hk : Q.chi.colour k=beltColour B)
    (ha : beltRoot Q A i ∉ W) (hpos : ∀ t, A<t → t ≤ B → IsNonneg (tracked Q W A i t))
    (hend : tracked Q W A i B = simpleRoot k) :
    ∃ z ∈ AddSubmonoid.closure (beltRelations Q), ∀ h, (∀ w ∈ W, h w=0) →
      z h = h (beltRoot Q A i) + h (beltRoot Q B k) := by
  let Z := tracked Q W A i
  have hA : A ≤ Q.chi.order := by omega
  have h0 : Z (A+1) = simpleRoot i := tracked_first Q W A i (by omega) hi ha
  have H (n : ℕ) (ha' : A < n) (hn : n ≤ B) :
      ∃ z ∈ AddSubmonoid.closure (beltRelations Q), ∀ h, (∀ w ∈ W, h w=0) →
        z h = h (beltRoot Q A i)-potential Q n (Z n) h := by
    induction n with
    | zero => omega
    | succ t ih =>
      by_cases heq : t=A
      · subst t
        refine ⟨meshCost Q A (simpleRoot i),meshCost_mem Q A hA _ (positive_simple' Q i),?_⟩
        intro h _
        rw [h0,cost_identity Q A 0 (simpleRoot i) h (by
          intro j hne
          have hij : i ≠ j := fun eq => hne (eq ▸ hi)
          simp [simpleRoot,hij]),zero_potential,single_charge_start Q A i hi]
        ring
      · obtain ⟨z,hz,he⟩ := ih (by omega) (by omega)
        refine ⟨z + meshCost Q t (Z (t+1)),AddSubmonoid.add_mem _ hz
          (meshCost_mem Q t (by omega) _ (hpos _ (by omega) hn)),?_⟩
        intro h hw
        have lim : t ≤ Q.chi.order+1 := by omega
        have step : Z (t+1)=grp Q (advance Q W t) (Z t) := tracked_step Q W A i t
        have hoff (j) (hj : Q.chi.colour j ≠ beltColour t) : Z (t+1) j = Z t j := by
          rw [step,advance_coord Q W t lim,if_neg (fun H => hj H.1)]
        rw [Pi.add_apply,he h hw,cost_identity Q t (Z t) (Z (t+1)) h hoff]
        rw [show charge Q t (Z t) (Z (t+1)) h = 0 from step ▸ charge_interior Q W t lim (Z t) h hw]
        ring
  obtain ⟨z,hz,he⟩ := H B hAB le_rfl
  refine ⟨z,hz,?_⟩
  intro h hw
  have close := cost_identity Q B (simpleRoot k) 0 h (by
    intro j hj
    have hkj : k≠j := fun eq => hj (eq ▸ hk)
    simp [simpleRoot,hkj])
  rw [zero_cost,Pi.zero_apply,zero_potential,single_charge_end Q B k hk] at close
  have hh := he h hw
  change Z B = simpleRoot k at hend
  rw [hend] at hh
  linarith

theorem cone_sub_linear (Q : CoxFactor) {z : ((Q.B →₀ ℝ) → ℝ) → ℝ} (hz : z ∈ AddSubmonoid.closure (beltRelations Q))
    (h : (Q.B →₀ ℝ) → ℝ) (L : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) : z (fun y => h y-L y) = z h := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨a,b,W,ta,tb,c,_,_,_,_,he,_,rfl⟩ := hz
    exact wall_sub_linear Q _ _ _ _ _ _ (relation_on_labels Q he) h L
  | zero => rfl
  | add x y _ _ hx hy => exact congrArg₂ (·+·) hx hy

theorem ordered_wall_decomposition (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A B : ℕ) (i k : Q.B)
    (hAB : A≤B) (hB : B ≤ Q.chi.order+1) (hi : Q.chi.colour i=beltColour A) (hk : Q.chi.colour k=beltColour B)
    (ha : beltRoot Q A i ∉ W) (hb : beltRoot Q B k ∉ W) (hab : beltRoot Q A i ≠ beltRoot Q B k)
    (hCa : IsCluster Q (insert (beltRoot Q A i) W)) (hCb : IsCluster Q (insert (beltRoot Q B k) W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (htb : 0<tb)
    (he : ta • HXRF.lam Q (beltRoot Q A i) + tb • HXRF.lam Q (beltRoot Q B k) = ∑ w ∈ W,c w • HXRF.lam Q w) :
    wallForm Q (beltRoot Q A i) (beltRoot Q B k) W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  obtain ⟨hlt,hpos,hend⟩ := tracked_positive Q W A B i k hAB hB hi hk ha hb hab hCa hCb
  obtain ⟨z,hz,hev⟩ := cost_between Q W A B i k hlt hB hi hk ha hpos hend
  let a := beltRoot Q A i
  let b := beltRoot Q B k
  have H : wallForm Q a b W ta tb c = tb • z := by
    funext h
    let L := (interpolate Q (insert a W) h).comp (lamLinear Q)
    let f := fun x => h x - L x
    have hf (x) (hx : x ∈ insert a W) : f x=0 := by
      change h x-interpolate Q _ h (HXRF.lam Q x) = 0
      rw [interpolate_on Q hCa h x hx,sub_self]
    have hfW := fun w (hw : w ∈ W) => hf w (Finset.mem_insert_of_mem hw)
    have wall := wall_sub_linear Q _ _ _ _ _ _ (relation_on_labels Q he) h L
    change wallForm Q a b W ta tb c f = wallForm Q a b W ta tb c h at wall
    have hv : z f = f a+f b := hev f hfW
    change wallForm Q a b W ta tb c h = tb*z h
    rw [← wall,← cone_sub_linear Q hz h L]
    change ta*f a + tb*f b - ∑ w ∈ W, c w * f w = tb * z f
    rw [hv,hf _ (Finset.mem_insert_self _ _),Finset.sum_eq_zero (fun w hw => by rw [hfW w hw,mul_zero])]
    ring
  rw [H]
  exact belt_smul Q hz htb.le

/-- Every exchange wall form is a finite sum of relations with single-level positive support. -/
theorem wall_decomposition (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b : Q.B →₀ ℝ)
    (ha : a ∉ W) (hb : b ∉ W) (hab : a≠b) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0<ta) (htb : 0<tb)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W,c w • HXRF.lam Q w) :
    wallForm Q a b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  have levs := (F44.levels_L1 Q).2.1
  obtain ⟨A,⟨hA',hLa⟩,_⟩ := levs a (labels_in_ap Q hA.1 (Finset.mem_insert_self _ _))
  obtain ⟨B,⟨hB',hLb⟩,_⟩ := levs b (labels_in_ap Q hB.1 (Finset.mem_insert_self _ _))
  obtain ⟨i,hi,rfl⟩ := (belt_level Q A hA') ▸ hLa
  obtain ⟨k,hk,rfl⟩ := (belt_level Q B hB') ▸ hLb
  rcases le_total A B with hle|hle
  · exact ordered_wall_decomposition Q W A B i k hle hB' hi hk ha hb hab hA hB ta tb c htb he
  · have H := ordered_wall_decomposition Q W B A k i hle hA' hk hi hb ha hab.symm hB hA tb ta c hta
      ((add_comm _ _).trans he)
    have eqn : wallForm Q (beltRoot Q A i) (beltRoot Q B k) W ta tb c =
        wallForm Q (beltRoot Q B k) (beltRoot Q A i) W tb ta c := by
      funext h
      unfold wallForm
      rw [add_comm]
    exact eqn.symm ▸ H

theorem belt_of_negative_wall (Q : CoxFactor) (i : Q.B) (W : Finset (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ)
    (ha : -simpleRoot i ∉ W) (hb : b ∉ W) (hab : -simpleRoot i ≠ b)
    (hA : IsCluster Q (insert (-simpleRoot i) W)) (hB : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta) (htb : 0 < tb)
    (he : ta • HXRF.lam Q (-simpleRoot i) + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    wallForm Q (-simpleRoot i) b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  exact wall_decomposition Q W (-simpleRoot i) b ha hb hab hA hB ta tb c hta htb he

end U07Aux

theorem unitProof_ConvAll : ConvAll := by
  intro Q
  apply U07Aux.conv_of_negative Q
  intro i b r hr W ha hb hab hA hB ta tb c hta htb he
  exact U07Aux.abs_of_decomposition Q r hr
    (U07Aux.belt_of_negative_wall Q i W b ha hb hab hA hB ta tb c hta htb he)

end HXRF

