/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.Algebra.CyclicQuotient
import all Library.ThirdParty.Algebra.Category.GradedModuleCat.Abelian
import all Library.ThirdParty.Algebra.Category.GradedModuleCat.Basic
import all Library.ThirdParty.Algebra.Cluster.ExchangeMatrix.Basic
import all Library.ThirdParty.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
import all Library.ThirdParty.Algebra.DirectSum.Internal
import all Library.ThirdParty.Algebra.Homology.Curved.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Abelian
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Biproduct
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.ClosedCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cokernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Basic
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangle
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.DGCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Frobenius
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Graded
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.HomComplex
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Homotopy
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Kernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Shift
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Stable
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Suspension
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Triangulated
import all Library.ThirdParty.Algebra.Homology.DG.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Basic
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Complex
import all Library.ThirdParty.Algebra.Homology.Ginzburg.Basic
import all Library.ThirdParty.Algebra.Homology.Ginzburg.ThreeDimensional
import all Library.ThirdParty.Algebra.Homology.Monoidal.Summand
import all Library.ThirdParty.Algebra.Homology.Monoidal.Tensor.Differential
import all Library.ThirdParty.Algebra.Homology.SquareZero
import all Library.ThirdParty.Algebra.Module.GradedModule.DirectSum
import all Library.ThirdParty.Algebra.Module.GradedModule.Internal
import all Library.ThirdParty.Algebra.Module.GradedModule.Opposite
import all Library.ThirdParty.Algebra.Module.GradedModule.Prod
import all Library.ThirdParty.Algebra.Module.GradedModule.Quotient
import all Library.ThirdParty.Algebra.Module.GradedModule.Shift
import all Library.ThirdParty.Algebra.Module.Submodule.Ker
import all Library.ThirdParty.Algebra.Ring.NegOnePow
import all Library.ThirdParty.CategoryTheory.DG.Basic
import all Library.ThirdParty.CategoryTheory.DG.ClosedCategory
import all Library.ThirdParty.CategoryTheory.DG.Functor
import all Library.ThirdParty.CategoryTheory.DG.HomComplexData
import all Library.ThirdParty.CategoryTheory.DG.HomotopyCategory
import all Library.ThirdParty.CategoryTheory.DG.Preadditive
import all Library.ThirdParty.CategoryTheory.Exact.Abelian
import all Library.ThirdParty.CategoryTheory.Exact.BaseChange
import all Library.ThirdParty.CategoryTheory.Exact.Bicartesian
import all Library.ThirdParty.CategoryTheory.Exact.Biproduct
import all Library.ThirdParty.CategoryTheory.Exact.Conflation
import all Library.ThirdParty.CategoryTheory.Exact.ExactStructure
import all Library.ThirdParty.CategoryTheory.Exact.Frobenius
import all Library.ThirdParty.CategoryTheory.Exact.Functor
import all Library.ThirdParty.CategoryTheory.Exact.Injective
import all Library.ThirdParty.CategoryTheory.Exact.KernelCokernelPair
import all Library.ThirdParty.CategoryTheory.Exact.Opposite
import all Library.ThirdParty.CategoryTheory.Exact.Projective
import all Library.ThirdParty.CategoryTheory.Exact.Split
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Autoequivalence
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Basic
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Cone
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Connecting
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Loop
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Presentation
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Pretriangulated
import all Library.ThirdParty.CategoryTheory.Exact.Stable.ProjectivePresentation
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Rotation
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Shift
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Suspension
import all Library.ThirdParty.CategoryTheory.Exact.Stable.TriangleMorphism
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Triangulated
import all Library.ThirdParty.CategoryTheory.Exact.Stable.Triangulation
import all Library.ThirdParty.CategoryTheory.Limits.Shapes.Biproduct
import all Library.ThirdParty.CategoryTheory.Localization.Triangulated
import all Library.ThirdParty.CategoryTheory.ObjectProperty
import all Library.ThirdParty.CategoryTheory.ObjectPropertyParts.FactorsThrough
import all Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.Additive
import all Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.Basic
import all Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.Equivalence
import all Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough
import all Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.Functor
import all Library.ThirdParty.CategoryTheory.Shift.Autoequivalence
import all Library.ThirdParty.CategoryTheory.Shift.Intertwining
import all Library.ThirdParty.CategoryTheory.Shift.Sequence
import all Library.ThirdParty.CategoryTheory.Triangulated.Signs
import all Library.ThirdParty.Combinatorics.Quiver.PathWeight
import all Library.ThirdParty.Combinatorics.Quiver.Prefunctor
import all Library.ThirdParty.Combinatorics.Quiver.Symmetric
import all Library.ThirdParty.Combinatorics.Quiver.TotalPath
import all Library.ThirdParty.Extra.Algebra.ClusterScattering.TropicalSeed
import all Library.ThirdParty.LinearAlgebra.Graded.ExtendByZero
import all Library.ThirdParty.LinearAlgebra.Graded.LinearMap
import all Library.ThirdParty.LinearAlgebra.Matrix.OneSubVecMulVec
import all Library.ThirdParty.LinearAlgebra.Quotient.Prod
import all Library.ThirdParty.RepresentationTheory.Quiver.FirstArrow
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Cyclic.Derivative
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Derivation
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Grading
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Map
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.TrivialCoeff
import all Library.ThirdParty.RepresentationTheory.Quiver.Preprojective.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.Symmetrify
public import Library.MilnorTools.DGNArrowMul
public import Library.MilnorTools.SubShiftLinear
public import Library.MilnorTools.HrtNonneg

@[expose] public section

/-!
# Simple objects of the category D_N, their Hom spaces, duality and the Euler form

HAND PROOF. Let `N ≥ 3`, let `Γ` be the Ginzburg dg algebra of dimension `N` with potential `0`, let `P_i = e_i Γ`, and let `I_i` be the part of `P_i` spanned
by the paths of positive length. (1) `kproj_P`, `kproj_I`: these modules are h-projective. The cone `S_i` of `I_i → P_i` is an object with cohomology of
dimension one at the node `i`, so it is a simple object (`isSimpleAt_So`). (2) `simple_iso`: an object with this cohomology maps to the module of dimension one
by truncation; at a node without a loop this gives an isomorphism, so the simple object is unique. (3) `k0gen`: if the quiver has no oriented cycle, each object
is built from the simple objects, so their classes generate `K_0`. The Euler characteristic at a node is additive and is `δ_ij` on the simple objects
(`chi_simple`), so the classes are a basis. (4) `dim_So`: a map `S_i → S_j[m]` is given by its values on the generators of `Γ`. So the dimensions are `δ_ij`,
the number of arrows `j → i`, the number of arrows `i → j`, and `δ_ij`, in the degrees `0`, `1`, `N - 1`, `N`. (5) `nondeg_cl`, `cy_So`: the composition into
`Hom(S_i, S_i[N])` is not degenerate, by a computation with `d t_i`, and then by induction over the build-up of an object. (6) `val`, `add1`, `add2`, `symm`:
the Euler form has the values that follow from (4), it is additive in both variables by the long exact sequences, and it has the symmetry `(-1)^N` by (5).
`unitProof_HEARTN` collects these statements.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace HEARTN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG SMCD DN

section Statement

variable (N : ℤ) (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- The quiver on `B` has no oriented circle: each path from a node to itself has length 0. -/
def NoCirc (B : Type) [Quiver.{0} B] : Prop := ∀ (i : B) (p : Quiver.Path i i), p.length = 0

/-- The quiver on `B` is an orientation of the diagram of a finite irreducible simply laced Coxeter group (types A, D, E). -/
def Dyn (B : Type) [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop :=
  ∃ (M : CoxeterMatrix B) (W : Type) (_ : Group W) (_ : Finite W) (_ : CoxeterSystem M W), F16.IsIrreducible M ∧ (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) ∧ VIII10C.IsOrient M

/-- `S i` is a simple object at the node `i` of `D_N`, for each `i`. -/
def Simples (S : B → DQN B N) : Prop := ∀ i, IsSimpleAtN N i (S i)

/-- existence, for each finite quiver -/
def EX : Prop := ∀ i : B, ∃ S : DQN B N, IsSimpleAtN N i S

/-- uniqueness, at each node without a loop -/
def UNIQ : Prop := ∀ i : B, IsEmpty (i ⟶ i) → ∀ S S' : DQN B N, IsSimpleAtN N i S → IsSimpleAtN N i S' → Nonempty (S ≅ S')

/-- independence, for each finite quiver: additive functions `χ_i` with the value `δ_ij` at a simple object at `j` -/
def CHAR [DecidableEq B] : Prop := ∃ χ : B → DQN B N → ℤ, (∀ i, Addv (χ i)) ∧ ∀ (i j : B) (S : DQN B N), IsSimpleAtN N j S → χ i S = if i = j then 1 else 0

/-- **K2 for `N`**: there is a family of simple objects; two such families are isomorphic at each node; for each such family the classes are a basis of `K_0`, and each object is in `Up S m` for some `m`. -/
def K2 : Prop := (∃ S : B → DQN B N, Simples N B S) ∧ ∀ S : B → DQN B N, Simples N B S →
  (∀ S' : B → DQN B N, Simples N B S' → ∀ i, Nonempty (S i ≅ S' i)) ∧ (∃ b : Module.Basis B ℤ (K0 (DQN B N)), ∀ i, b i = cls (S i)) ∧ ∀ E, ∃ m, Up S m E

def KFREE : Prop := ∀ S : B → DQN B N, Simples N B S → K0FREE.IsK0Basis S

/-- **K3 (b) for `N`**: all Hom spaces are finite-dimensional; `Hom(E, F[m])` is 0 for all but finitely many `m`; `Hom(S_i, S_j[m])` has the dimension `δ_ij`, `#(j → i)`, `#(i → j)`, `δ_ij` for `m = 0, 1, N - 1, N`, and 0 for the other `m`. -/
def K3b [DecidableEq B] : Prop := (∀ E F : DQN B N, Module.Finite ℂ (E ⟶ F)) ∧ (∀ E F : DQN B N, {m : ℤ | ∃ f : E ⟶ F⟦m⟧, f ≠ 0}.Finite) ∧
  ∀ S : B → DQN B N, Simples N B S → ∀ (i j : B) (m : ℤ), Module.finrank ℂ (S i ⟶ (S j)⟦m⟧) =
    if m = 0 then (if i = j then 1 else 0) else if m = 1 then Fintype.card (j ⟶ i) else if m = N - 1 then Fintype.card (i ⟶ j) else if m = N then (if i = j then 1 else 0) else 0

/-- **K4 for `N`**: for a simple object `S` and each `E` the composition `Hom(S, E) × Hom(E, S[N]) → Hom(S, S[N])` is not degenerate on the two sides. -/
def K4 : Prop := ∀ (i : B) (S : DQN B N), IsSimpleAtN N i S → ∀ E : DQN B N,
  (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦N⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦N⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

/-- each family of simple objects is a simple-minded collection -/
def SMCS : Prop := ∀ S : B → DQN B N, Simples N B S → SMC S

/-- **the Euler form** `χ(E,F) = ∑ (-1)^m dim Hom(E, F[m])` (`DICT.chi`) and the parity of `N`:
on the simple objects `χ(S_i,S_j) = (1 + (-1)^N) δ_ij - #(j → i) - (-1)^N #(i → j)`; `χ` is additive in the two variables; `χ(E,F) = (-1)^N χ(F,E)` for all `E`, `F`. -/
def EUL [DecidableEq B] : Prop :=
  (∀ S : B → DQN B N, Simples N B S → ∀ i j : B,
    DICT.chi (S i) (S j) = (if i = j then 1 + (N.negOnePow : ℤ) else 0) - (Fintype.card (j ⟶ i) : ℤ) - (N.negOnePow : ℤ) * (Fintype.card (i ⟶ j) : ℤ)) ∧
  (∀ E : DQN B N, Addv (DICT.chi E)) ∧ (∀ F : DQN B N, Addv fun E => DICT.chi E F) ∧ ∀ E F : DQN B N, DICT.chi E F = (N.negOnePow : ℤ) * DICT.chi F E

end Statement

def UNIT_HEARTN : Prop := ∀ N : ℤ, 3 ≤ N → ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)],
  EX N B ∧ UNIQ N B ∧ CHAR N B ∧ (NoCirc B → K2 N B ∧ KFREE N B ∧ K3b N B ∧ K4 N B ∧ SMCS N B ∧ EUL N B) ∧ (Dyn B → NoCirc B)

end HEARTN

end

section

namespace SIMPLESN

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra DN

/-- the dimension `N ≥ 3` -/
class Dim where
  N : ℤ
  h : 3 ≤ N

section Quiver

attribute [local implicit_reducible] GinzburgQuiver

variable [Dim] {Q : Type} [Quiver.{0} Q]

/-- the dimension -/
abbrev NN : ℤ := Dim.N

theorem hNN : 3 ≤ (NN : ℤ) := Dim.h

abbrev dgN : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ := degN NN

theorem dgN_inl {i j : Q} (a : i ⟶ j) : dgN (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) = 0 := rfl

theorem dgN_inr {i j : Q} (a : j ⟶ i) : dgN (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j) = 2 - NN := rfl

theorem dgN_loop (i : Q) : dgN (GinzburgHom.loop i) = 1 - NN := rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the dg algebra of dimension `N` -/
theorem gam : IsDGAlgebra (gradeBy ℂ (dgN (Q := Q))) (dGN Q NN) := gamN Q NN

variable (Q) in
/-- the category `D_N` -/
abbrev DQ : Type 1 := D (gam Q)

/-- the simple objects of `D_N` -/
def IsSimpleAt (i : Q) (S : DQ Q) : Prop := IsSimpleAtN NN i S

theorem dG_e (v : GinzburgQuiver Q) : dGN Q NN (vertexIdempotent ℂ v) = 0 := dGN_e NN v

theorem dG_double {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : dGN Q NN (ofArrow (GinzburgHom.double a)) = 0 := dGN_double NN a

theorem dG_loop (i : Q) : dGN Q NN (ofArrow (GinzburgHom.loop i)) = ginzburgMap ℂ (localPreprojectiveRelator ℂ i) := dGN_loop NN i

theorem dG_mul0 {m : ℤ} {x : pathAlgebra ℂ (GinzburgQuiver Q)} (hx : x ∈ gradeBy ℂ (dgN (Q := Q)) m) (y : pathAlgebra ℂ (GinzburgQuiver Q)) : dGN Q NN (x * y) = dGN Q NN x * y + m.negOnePow • (x * dGN Q NN y) := (gam Q).leibniz hx y

theorem dG_sq (x : pathAlgebra ℂ (GinzburgQuiver Q)) : dGN Q NN (dGN Q NN x) = 0 := (gam Q).sq_zero x

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN

section Quiver

attribute [local implicit_reducible] GinzburgQuiver

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the algebra `Γ` -/
abbrev Gm : Type := pathAlgebra ℂ (GinzburgQuiver Q)

variable (Q) in
/-- the pieces of `Γ` -/
noncomputable abbrev Gr : ℤ → Submodule ℂ (Gm Q) := gradeBy ℂ (dgN (Q := Q))

variable (Q) in
/-- the differential of `Γ` -/
noncomputable abbrev dG : Gm Q →ₗ[ℂ] Gm Q := dGN Q NN

/-- the idempotent `e_i` -/
noncomputable abbrev ei (i : Q) : Gm Q := vertexIdempotent ℂ (show GinzburgQuiver Q from i)

/-- the character `ε_i` of `Γ`: the coefficient of the trivial path at `i` -/
noncomputable def eps (i : Q) : Gm Q →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : GinzburgQuiver Q => ℂ) i).comp (trivialCoeff ℂ (GinzburgQuiver Q))

theorem eps_apply (i : Q) (x : Gm Q) : eps i x = trivialCoeff ℂ (GinzburgQuiver Q) x i := rfl

theorem eps_self (i : Q) : eps i (ei i) = 1 := by
  classical
  rw [eps_apply, trivialCoeff_vertexIdempotent]; exact Pi.single_eq_same (M := fun _ : GinzburgQuiver Q => ℂ) _ _

theorem eps_ne {i j : Q} (hij : i ≠ j) : eps i (ei j) = 0 := by
  classical
  rw [eps_apply, trivialCoeff_vertexIdempotent]; exact Pi.single_eq_of_ne (M := fun _ : GinzburgQuiver Q => ℂ) hij _

theorem eps_arrow (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : eps i (ofArrow e) = 0 := by
  rw [eps_apply, trivialCoeff_ofArrow]; rfl

theorem ei_mem (i : Q) : ei i ∈ Gr Q 0 := vertexIdempotent_mem_gradeBy_zero _ _

theorem ei_mul (i : Q) : ei i * ei i = ei i := vertexIdempotent_mul_self _

theorem d_ei (i : Q) : dG Q (ei i) = 0 := dG_e _

theorem d_ei_mul (i : Q) (x : Gm Q) : dG Q (ei i * x) = ei i * dG Q x := by
  rw [(gam Q).leibniz (ei_mem i) x, d_ei, zero_mul, zero_add, Int.negOnePow_zero, one_smul]

/-- the character is 0 in the degrees that are not 0 -/
theorem eps_deg (i : Q) {p : ℤ} (hp : p ≠ 0) {x : Gm Q} (hx : x ∈ Gr Q p) : eps i x = 0 := by
  rw [eps_apply, trivialCoeff_apply]
  by_contra h
  exact hp (((mem_gradeBy_iff.1 hx) _ (Finsupp.mem_support_iff.2 h)).symm.trans (by simp))

theorem deg_le : ∀ {a b : GinzburgQuiver Q} (e : a ⟶ b), dgN (Q := Q) e ≤ 0
  | _, _, .double (.inl a) => (dgN_inl a).le
  | _, _, .double (.inr a) => (dgN_inr a).le.trans (by have := hNN; omega)
  | _, _, .loop v => (dgN_loop v).le.trans (by have := hNN; omega)

/-- `Γ` lies in the degrees `≤ 0` -/
theorem gr_pos {p : ℤ} (hp : 0 < p) {x : Gm Q} (hx : x ∈ Gr Q p) : x = 0 := by
  have hw : ∀ {a b : GinzburgQuiver Q} (q : Quiver.Path a b), q.addWeight (dgN (Q := Q)) ≤ 0 := by
    intro a b q
    induction q with
    | nil => simp
    | cons q e ih =>
      have := deg_le e
      rw [Quiver.Path.addWeight_cons]; omega
  have h0 : (pathAlgebraBasis ℂ (GinzburgQuiver Q)).repr x = 0 := by
    ext y
    by_contra h
    have := (mem_gradeBy_iff.1 hx) y (Finsupp.mem_support_iff.2 h)
    have := hw y.2.2
    omega
  exact (LinearEquiv.map_eq_zero_iff _).1 h0

/-- the arrows with the differential 0 -/
def Z0 : Set (Gm Q) := {x | ∃ (j k : GinzburgQuiver Q) (e : j ⟶ k), x = ofArrow e ∧ dG Q (ofArrow e) = 0}

variable (Q) in
/-- the arrows -/
def Ar : Set (Gm Q) := {x | ∃ (j k : GinzburgQuiver Q) (e : j ⟶ k), x = ofArrow e}

theorem d_double {i j : Q} : ∀ a : (i ⟶ j) ⊕ (j ⟶ i), dG Q (ofArrow (GinzburgHom.double a)) = 0
  | .inl a => dG_double (.inl a)
  | .inr a => (dG_double (.inr a)).trans (by simp)

theorem d_loop (v : Q) : dG Q (ofArrow (GinzburgHom.loop v)) = ginzburgMap ℂ (localPreprojectiveRelator ℂ v) := dG_loop v

theorem loop_mem (v : Q) : (ofArrow (GinzburgHom.loop v) : Gm Q) ∈ Gr Q (1 - NN) := by
  have := ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) (GinzburgHom.loop v)
  rwa [dgN_loop v] at this

theorem d_arrow_deg (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), eps i (dG Q (ofArrow e)) = 0
  | _, _, .double a => (congrArg _ (d_double a)).trans (map_zero _)
  | _, _, .loop v => eps_deg i (p := 1 - NN + 1) (by have := hNN; omega) ((gam Q).map_mem (loop_mem v))

theorem double_mul_mem {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) (y : Gm Q) : ofArrow (GinzburgHom.double a) * y ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)) :=
  Submodule.smul_mem _ (op y) (Submodule.subset_span ⟨i, j, _, rfl, d_double a⟩)

/-- the differential of an arrow is in the right ideal of the arrows with the differential 0 -/
theorem d_arrow_mem : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), dG Q (ofArrow e) ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))
  | _, _, .double a => by
    have := d_double a
    exact (show dG Q (ofArrow (GinzburgHom.double a)) = 0 from this) ▸ Submodule.zero_mem _
  | _, _, .loop v => by
    refine (d_loop v).symm ▸ ?_
    rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · rw [map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow]
      exact double_mul_mem _ _
    · rw [map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow]
      exact double_mul_mem _ _

/-- `ε_i d = 0` -/
theorem eps_d (i : Q) (x : Gm Q) : eps i (dG Q x) = 0 := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul]
    obtain ⟨a, b, p⟩ := y
    suffices eps i (dG Q (ofPath ⟨a, b, p⟩)) = 0 by rw [this, smul_zero]
    induction p with
    | nil => rw [← vertexIdempotent_eq_ofPath]; exact (congrArg _ (d_ei (Q := Q) a)).trans (map_zero _)
    | cons p e ih =>
      rw [← ofArrow_mul_ofPath, (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) e), map_add, map_mul, d_arrow_deg (Q := Q), zero_mul, zero_add, Units.smul_def, map_zsmul, map_mul, eps_arrow (Q := Q), zero_mul, smul_zero]

theorem sum_eps_ei (a : Q) : ∑ j : Q, eps j (ei a) • ei j = ei a := by
  classical
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [eps_ne hj, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), eps_self, one_smul]

/-- each element of `Γ` is a combination of the trivial paths and an element of the right ideal of the arrows -/
theorem gen (x : Gm Q) : x - ∑ j : Q, eps j x • ei j ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    simp only [map_add, add_smul, Finset.sum_add_distrib]; abel
  | single y c =>
    have key : (ofPath y : Gm Q) - ∑ j : Q, eps j (ofPath y : Gm Q) • ei j ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
      obtain ⟨a, b, p⟩ := y
      cases p with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath]
        have := sum_eps_ei (Q := Q) a
        exact (sub_eq_zero.2 this.symm : (vertexIdempotent ℂ a : Gm Q) - _ = 0) ▸ Submodule.zero_mem _
      | cons p e =>
        rw [← ofArrow_mul_ofPath, Finset.sum_eq_zero fun j _ => by rw [map_mul, eps_arrow, zero_mul, zero_smul], sub_zero]
        exact Submodule.smul_mem _ (op (ofPath _)) (Submodule.subset_span ⟨_, _, e, rfl⟩)
    have := ((Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)).restrictScalars ℂ).smul_mem c key
    rw [single_eq_smul_ofPath]
    convert (Submodule.restrictScalars_mem _ _ _).1 this using 1
    simp only [map_smul, smul_sub, Finset.smul_sum, smul_assoc]

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- `P_i = e_i Γ` -/
def PU (i : Q) : Submodule (Gm Q)ᵐᵒᵖ (Gm Q) where
  carrier := {x | ei i * x = x}
  add_mem' {x y} hx hy := show ei i * (x + y) = x + y by rw [mul_add, show ei i * x = x from hx, show ei i * y = y from hy]
  zero_mem' := mul_zero _
  smul_mem' c x hx := by
    show ei i * (x * c.unop) = x * c.unop
    rw [← mul_assoc, show ei i * x = x from hx]

/-- `I_i = e_i Γ_+` -/
def IU (i : Q) : Submodule (Gm Q)ᵐᵒᵖ (Gm Q) where
  carrier := {x | ei i * x = x ∧ eps i x = 0}
  add_mem' {x y} hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨mul_zero _, map_zero _⟩
  smul_mem' c x hx := by
    refine ⟨?_, ?_⟩
    · show ei i * (x * c.unop) = x * c.unop
      rw [← mul_assoc, hx.1]
    · show eps i (x * c.unop) = 0
      rw [map_mul, hx.2, zero_mul]

theorem ei_dec (i : Q) (p : ℤ) (x : Gm Q) : (DirectSum.decompose (Gr Q) (ei i * x) p : Gm Q) = ei i * DirectSum.decompose (Gr Q) x p := by
  have := DirectSum.coe_decompose_mul_add_of_left_mem (Gr Q) (j := p) (b := x) (ei_mem i)
  rwa [zero_add] at this

theorem eps_dec (i : Q) (p : ℤ) {x : Gm Q} (hx : eps i x = 0) : eps i (DirectSum.decompose (Gr Q) x p : Gm Q) = 0 := by
  classical
  by_cases hp : p = 0
  · subst hp
    rw [← DirectSum.sum_support_decompose (Gr Q) x, map_sum] at hx
    by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose (Gr Q) x).support
    · rwa [Finset.sum_eq_single_of_mem 0 h0 fun q _ hq => eps_deg i hq (SetLike.coe_mem _)] at hx
    · rw [DFinsupp.notMem_support_iff.1 h0]; exact map_zero _
  · exact eps_deg i hp (SetLike.coe_mem _)

noncomputable abbrev Pm (i : Q) : Mdl (gam Q) := sub (reg (gam Q)) (PU i) (fun p x hx => (ei_dec i p x).symm.trans (by rw [show ei i * x = x from hx]))
  fun x hx => (d_ei_mul i x).symm.trans (congrArg _ hx)

noncomputable abbrev Im (i : Q) : Mdl (gam Q) := sub (reg (gam Q)) (IU i) (fun p x hx => ⟨(ei_dec i p x).symm.trans (by rw [show ei i * x = x from hx.1]), eps_dec i p hx.2⟩)
  fun x hx => ⟨(d_ei_mul i x).symm.trans (congrArg _ hx.1), eps_d i x⟩

/-- `P_i` is K-projective -/
theorem kproj_P (i : Q) : KProj (gam Q) (Hof (Pm i)) := by
  refine (kproj_iff _).2 fun N hN f => ?_
  let e : Pm i := ⟨ei i, ei_mul i⟩
  have he : (Pm i).differential e = 0 := Subtype.ext (d_ei i)
  obtain ⟨y, hy⟩ := hN (closedHom f e) ((differential_closedHom f e).trans (by rw [he, map_zero]))
  obtain ⟨m, hm, hm'⟩ := hom_bnd N (p := 0) (q := -1) (by norm_num) (closedHom_mem f (show e ∈ (Pm i).grading 0 from ei_mem i)) hy
  let K : Pm i →ₗ[(Gm Q)ᵐᵒᵖ] N :=
    { toFun := fun x => op x.1 • m
      map_add' := fun x y => by
        show op (x.1 + y.1) • m = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • m = c • op x.1 • m
        rw [op_mul, op_unop, mul_smul] }
  refine ⟨⟨K, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => act_mem N rfl (show x.1 ∈ Gr Q p from hx) hm)⟩, fun x => ?_⟩
  have h1 : x = op x.1 • e := Subtype.ext (show x.1 = ei i * x.1 from x.2.symm)
  have h2 : closedHom f x = op x.1 • N.differential m := by
    conv_lhs => rw [h1]
    rw [map_smul, hm']
  rw [h2]
  show _ = N.differential (op x.1 • m) + op (dG Q x.1) • m
  rw [N.isCurvedDGRightModule.leibniz hm, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]; abel

section Kf

variable {N : Mdl (gam Q)}

/-- the right linear map on the arrow ideal that sends the arrow `e` to `n e` -/
noncomputable def Kf (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) : Gm Q →ₗ[ℂ] N :=
  liftLinear ℂ fun y => match y with
    | ⟨_, _, .nil⟩ => 0
    | ⟨a, _, .cons p e⟩ => op (ofPath ⟨a, _, p⟩ : Gm Q) • n _ _ e

variable (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N)

theorem Kf_nil (a : GinzburgQuiver Q) : Kf n (ofPath ⟨a, a, .nil⟩) = 0 := liftLinear_ofPath ℂ _ _

theorem Kf_cons {a j k : GinzburgQuiver Q} (p : Quiver.Path a j) (e : j ⟶ k) : Kf n (ofPath ⟨a, k, p.cons e⟩) = op (ofPath ⟨a, j, p⟩ : Gm Q) • n _ _ e := liftLinear_ofPath ℂ _ _

theorem Kf_arrow {j k : GinzburgQuiver Q} (e : j ⟶ k) (y : Gm Q) : Kf n (ofArrow e * y) = op (vertexIdempotent ℂ j * y) • n j k e := by
  induction y using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, mul_add, MulOpposite.op_add, add_smul]
  | single y c =>
    rw [single_eq_smul_ofPath, mul_smul_comm, map_smul, mul_smul_comm, op_smul, smul_assoc]
    congr 1
    obtain ⟨a, b, p⟩ := y
    by_cases hb : b = j
    · subst hb
      rw [ofArrow_mul_ofPath, Kf_cons, vertexIdempotent_mul_ofPath]
    · rw [vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hb), ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (by exact hb), map_zero, op_zero, zero_smul]

theorem Kf_smul {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) : ∀ b : Gm Q, Kf n (x * b) = op b • Kf n x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, k, e, rfl⟩ := hx
    intro b
    have h1 := Kf_arrow n e 1
    rw [mul_one, mul_one] at h1
    rw [h1, Kf_arrow, op_mul, mul_smul]
  | zero => intro b; rw [zero_mul, map_zero, smul_zero]
  | add x y _ _ hx hy => intro b; rw [add_mul, map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx =>
    intro b
    show Kf n (x * c.unop * b) = op b • Kf n (x * c.unop)
    rw [mul_assoc, hx, hx, op_mul, mul_smul]

theorem Kf_mem (hn : ∀ j k e, n j k e ∈ N.grading (dgN (Q := Q) e - 1)) {p : ℤ} {x : Gm Q} (hx : x ∈ Gr Q p) : Kf n x ∈ N.grading (p + -1) := by
  have h1 : Gr Q p ≤ (N.grading (p + -1)).comap (Kf n) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b, q⟩, hq, rfl⟩
    show Kf n (ofPath ⟨a, b, q⟩) ∈ N.grading (p + -1)
    cases q with
    | nil => rw [Kf_nil]; exact Submodule.zero_mem _
    | cons q e =>
      rw [Kf_cons]
      have hq' : (q.cons e).addWeight (dgN (Q := Q)) = p := hq
      rw [Quiver.Path.addWeight_cons] at hq'
      exact act_mem N (p := q.addWeight (dgN (Q := Q))) (by omega) (ofPath_mem_gradeBy (k := ℂ) (dgN (Q := Q)) ⟨a, _, q⟩) (hn _ _ e)
  exact h1 hx

end Kf

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem arrow_r {j k : GinzburgQuiver Q} (e : j ⟶ k) : (ofArrow e : Gm Q) * ei (Q := Q) j = ofArrow e := by
  rw [ofArrow_eq_ofPath]; exact ofPath_mul_vertexIdempotent (k := ℂ) e.toPath

theorem arrow_l (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (hk : k = i) : ei i * (ofArrow e : Gm Q) = ofArrow e := by
  have h1 : (vertexIdempotent ℂ k : Gm Q) * ofArrow e = ofArrow e := by rw [ofArrow_eq_ofPath]; exact vertexIdempotent_mul_ofPath (k := ℂ) e.toPath
  have h2 : ei i = vertexIdempotent ℂ k := congrArg (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) hk.symm
  rw [h2]; exact h1

theorem arrow_l0 (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (hk : k ≠ i) : ei i * (ofArrow e : Gm Q) = 0 := by
  rw [ofArrow_eq_ofPath]; exact vertexIdempotent_mul_ofPath_of_ne (k := ℂ) (Q := GinzburgQuiver Q) ⟨j, k, e.toPath⟩ (Ne.symm hk)

theorem ei_mul_mem (i : Q) {x : Gm Q} (hx : eps i x = 0) : ei i * x ∈ IU i :=
  ⟨by rw [← mul_assoc, ei_mul], by rw [map_mul, hx, mul_zero]⟩

/-- the element `e_i e` of `I_i`, for an arrow `e` -/
noncomputable def xe (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : Im i := ⟨ei i * ofArrow e, ei_mul_mem i (eps_arrow i e)⟩

/-- `I_i` lies in the right ideal of the arrows -/
theorem IU_le (i : Q) {x : Gm Q} (hx : x ∈ IU i) : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
  have h1 := gen x
  rwa [Finset.sum_eq_zero fun j _ => ?_, sub_zero] at h1
  by_cases hj : j = i
  · rw [hj, hx.2, zero_smul]
  · rw [← hx.1, map_mul, eps_ne hj, zero_mul, zero_smul]

/-- a right linear map on `I_i` that is 0 on the elements `e_i e`, `e` in the set `T` of arrows, is 0 on the right ideal of `T` -/
theorem I_ext (i : Q) {N : Type} [AddCommGroup N] [Module (Gm Q)ᵐᵒᵖ N] (F : IU i →ₗ[(Gm Q)ᵐᵒᵖ] N) {T : Set (Gm Q)}
    (hT : ∀ t ∈ T, ∃ ht : ei i * t ∈ IU i, F ⟨ei i * t, ht⟩ = 0) (x : IU i) (hx : x.1 ∈ Submodule.span (Gm Q)ᵐᵒᵖ T) : F x = 0 := by
  let L : Gm Q →ₗ[(Gm Q)ᵐᵒᵖ] Gm Q := { toFun := fun y => ei i * y, map_add' := mul_add _, map_smul' := fun c y => (mul_assoc _ _ _).symm }
  have h1 : Submodule.span (Gm Q)ᵐᵒᵖ T ≤ ((LinearMap.ker F).map (IU i).subtype).comap L := by
    refine Submodule.span_le.2 fun t ht => ?_
    obtain ⟨h2, h3⟩ := hT t ht
    exact ⟨⟨_, h2⟩, h3, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h1 hx
  have : y = x := Subtype.ext (hy'.trans x.2.1)
  exact this ▸ hy

section Kf

variable {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (hn : ∀ j k e, n j k e ∈ N.grading (dgN (Q := Q) e - 1))

/-- the right linear map of degree -1 on `I_i` with the values `n e` -/
noncomputable def KI (i : Q) : Cm (Im i) N :=
  ⟨{ toFun := fun x => Kf n x.1
     map_add' := fun x y => map_add _ _ _
     map_smul' := fun c x => Kf_smul n (IU_le i x.2) c.unop }, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => Kf_mem n hn hx)⟩

theorem Kf_congr {n' : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N} (h : ∀ j k e, dG Q (ofArrow e) = 0 → n' j k e = n j k e) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))) : ∀ b, Kf n' (x * b) = Kf n (x * b) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, k, e, rfl, he⟩ := hx; intro b; rw [Kf_arrow, Kf_arrow, h j k e he]
  | zero => intro b; rw [zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => intro b; rw [add_mul, map_add, map_add, hx, hy]
  | smul c x _ hx => intro b; show Kf n' (x * c.unop * b) = Kf n (x * c.unop * b); rw [mul_assoc, hx]

end Kf

set_option maxHeartbeats 1000000 in
/-- `I_i` is K-projective -/
theorem kproj_I (i : Q) : KProj (gam Q) (Hof (Im i)) := by
  refine (kproj_iff _).2 fun N hN f => ?_
  have hxd {j k : GinzburgQuiver Q} (e : j ⟶ k) : ((Im i).differential (xe i e)).1 = ei i * dG Q (ofArrow e) := d_ei_mul i _
  have hxg {j k : GinzburgQuiver Q} (e : j ⟶ k) : xe i e ∈ (Im i).grading (dgN (Q := Q) e) := by
    have := SetLike.mul_mem_graded (ei_mem i) (ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) e)
    rwa [zero_add] at this
  have hfe {j k : GinzburgQuiver Q} (e : j ⟶ k) : op (ei (Q := Q) j) • closedHom f (xe i e) = closedHom f (xe i e) := by
    rw [← map_smul]
    exact congrArg _ (Subtype.ext ((mul_assoc _ _ _).trans (congrArg (ei i * ·) (arrow_r e))))
  have hKe {j k : GinzburgQuiver Q} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (e : j ⟶ k) : N.differential (Kf n (ofArrow e)) = op (ei (Q := Q) j) • N.differential (n j k e) := by
    have h2 := Kf_arrow n e 1
    rw [mul_one, mul_one] at h2
    rw [h2]; exact N.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei (Q := Q) j)
  have s1 : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), ∃ m ∈ N.grading (dgN (Q := Q) e - 1), dG Q (ofArrow e) = 0 → N.differential m = closedHom f (xe i e) := fun j k e => by
    by_cases he : dG Q (ofArrow e) = 0
    · have h0 : (Im i).differential (xe i e) = 0 := Subtype.ext ((hxd e).trans (by rw [he, mul_zero]; rfl))
      obtain ⟨y, hy⟩ := hN (closedHom f (xe i e)) ((differential_closedHom f _).trans (by rw [h0, map_zero]))
      obtain ⟨m, hm, hm'⟩ := hom_bnd N (sub_add_cancel _ 1) (closedHom_mem f (hxg e)) hy
      exact ⟨m, hm, fun _ => hm'⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h he⟩
  choose n1 hn1 hd1 using s1
  let B1 := closedHomotopyBoundary (KI n1 hn1 i)
  have hB1 (x : Im i) : closedHom B1 x = N.differential (Kf n1 x.1) + Kf n1 ((Im i).differential x).1 := closedHom_closedHomotopyBoundary_apply _ x
  have hF1 (y : Im i) (hy : y.1 ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))) : closedHom f y - closedHom B1 y = 0 := by
    refine I_ext i (closedHom f - closedHom B1 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) ?_ y hy
    rintro _ ⟨j, k, e, rfl, he⟩
    refine ⟨(xe i e).2, ?_⟩
    show closedHom f (xe i e) - closedHom B1 (xe i e) = 0
    rw [hB1, hxd, he, mul_zero, map_zero, add_zero, ← hd1 j k e he, sub_eq_zero]
    by_cases hk : k = i
    · have h1 : (xe i e).1 = ofArrow e := arrow_l i e hk
      rw [h1, hKe, hd1 j k e he, hfe]
    · have h1 : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
      rw [hd1 j k e he, h1, map_zero]
      show 0 = N.differential (Kf n1 0)
      rw [map_zero, map_zero]
  have hdm {j k : GinzburgQuiver Q} (e : j ⟶ k) : ((Im i).differential (xe i e)).1 ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)) := by
    rw [(hxd e).trans (d_ei_mul i _).symm]
    by_cases hk : k = i
    · rw [arrow_l i e hk]; exact d_arrow_mem e
    · rw [arrow_l0 i e hk, map_zero]; exact Submodule.zero_mem _
  have s2 : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), ∃ m ∈ N.grading (dgN (Q := Q) e - 1), (dG Q (ofArrow e) = 0 → m = n1 j k e) ∧
      N.differential m = closedHom f (xe i e) - Kf n1 ((Im i).differential (xe i e)).1 := fun j k e => by
    by_cases he : dG Q (ofArrow e) = 0
    · exact ⟨n1 j k e, hn1 j k e, fun _ => rfl, by rw [hd1 j k e he, hxd, he, mul_zero, map_zero, sub_zero]⟩
    · have h0 : N.differential (closedHom f (xe i e) - Kf n1 ((Im i).differential (xe i e)).1) = 0 := by
        have h1 := hF1 _ (hdm e)
        rw [hB1, sub_eq_zero, sq0] at h1
        rw [map_sub, sub_eq_zero]
        refine (differential_closedHom f _).trans (h1.trans ?_)
        show _ + Kf n1 0 = _
        rw [map_zero, add_zero]
      obtain ⟨y, hy⟩ := hN _ h0
      have h2 : Kf n1 ((Im i).differential (xe i e)).1 ∈ N.grading (dgN (Q := Q) e) := by
        have := Kf_mem n1 hn1 (show ((Im i).differential (xe i e)).1 ∈ Gr Q _ from (Im i).isCurvedDGRightModule.isHomogeneous.map_mem (hxg e))
        rwa [add_neg_cancel_right] at this
      obtain ⟨m, hm, hm'⟩ := hom_bnd N (sub_add_cancel _ 1) (Submodule.sub_mem _ (closedHom_mem f (hxg e)) h2) hy
      exact ⟨m, hm, fun h => absurd h he, hm'⟩
  choose n2 hn2 h21 hd2 using s2
  refine ⟨KI n2 hn2 i, fun x => ?_⟩
  let B2 := closedHomotopyBoundary (KI n2 hn2 i)
  have hB2 (x : Im i) : closedHom B2 x = N.differential (Kf n2 x.1) + Kf n2 ((Im i).differential x).1 := closedHom_closedHomotopyBoundary_apply _ x
  have hK (e : Gm Q) (he : e ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))) : Kf n2 e = Kf n1 e := by
    have := Kf_congr n1 h21 he 1
    rwa [mul_one] at this
  suffices closedHom f x - closedHom B2 x = 0 from (sub_eq_zero.1 this).trans (hB2 x)
  refine I_ext i (closedHom f - closedHom B2 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) ?_ x (IU_le i x.2)
  rintro _ ⟨j, k, e, rfl⟩
  refine ⟨(xe i e).2, ?_⟩
  show closedHom f (xe i e) - closedHom B2 (xe i e) = 0
  rw [hB2, hK _ (hdm e), sub_eq_zero]
  by_cases hk : k = i
  · have h1 : (xe i e).1 = ofArrow e := arrow_l i e hk
    have h2 : op (ei (Q := Q) j) • Kf n1 ((Im i).differential (xe i e)).1 = Kf n1 ((Im i).differential (xe i e)).1 := by
      rw [← Kf_smul n1 (IU_le i ((Im i).differential (xe i e)).2)]
      congr 1
      have h3 := (Im i).isCurvedDGRightModule.leibniz_of_map_eq_zero (xe i e) (d_ei (Q := Q) j)
      have h4 : op (ei (Q := Q) j) • xe i e = xe i e := Subtype.ext ((mul_assoc _ _ _).trans (congrArg (ei i * ·) (arrow_r e)))
      rw [h4] at h3
      exact (congrArg Subtype.val h3).symm
    rw [h1, hKe, hd2, smul_sub, hfe, h2, sub_add_cancel]
  · have h1 : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
    rw [h1, map_zero, map_zero]
    show 0 = N.differential (Kf n2 0) + Kf n1 0
    rw [map_zero, map_zero, map_zero, add_zero]

/-- the inclusion `I_i → P_i` -/
noncomputable def incl (i : Q) : Cl (Im i) (Pm i) :=
  closedHomOf (M := Im i) (N := Pm i) (Submodule.inclusion (show IU i ≤ PU i from fun x hx => hx.1)) (fun p x hx => hx) fun x => rfl

theorem incl_apply (i : Q) (x : Im i) : (closedHom (incl i) x).1 = x.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := Im i) (N := Pm i) (Submodule.inclusion (show IU i ≤ PU i from fun x hx => hx.1)) (fun p x hx => hx) fun x => rfl) x)

noncomputable abbrev Sm (i : Q) : Mdl (gam Q) := cone (incl i)

theorem kproj_S (i : Q) : KProj (gam Q) (Hof (Sm i)) := kproj_cone _ (kproj_I i) (kproj_P i)

def IsSm (i : Q) (M : Mdl (gam Q)) : Prop :=
  ∃ x ∈ M.grading 0, M.differential x = 0 ∧ (∀ y, M.differential y ≠ x) ∧ (∀ z, M.differential z = 0 → ∃ (c : ℂ) (y : M), z = c • x + M.differential y) ∧
    ∃ y, op (ei i) • x = x + M.differential y

theorem fin_of_isSm {i : Q} {M : Mdl (gam Q)} (hM : IsSm i M) : FinCoh (gam Q) (Hof M) := by
  obtain ⟨x, -, -, -, h, -⟩ := hM
  refine (finCoh_iff (Hof M)).2 ⟨Submodule.span ℂ {x}, Submodule.fg_span_singleton x, fun z hz => ?_⟩
  obtain ⟨c, y, hy⟩ := h z hz
  exact ⟨c • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), y, hy⟩

/-- the generator `(0, e_i)` of the cohomology of `S_i` -/
noncomputable def x0 (i : Q) : Sm i := ((0, ⟨ei i, ei_mul i⟩) : Im i × Pm i)

theorem Sm_d (i : Q) (w : Im i) (u : Pm i) : (Sm i).differential ((w, u) : Im i × Pm i) = ((-(Im i).differential w, closedHom (incl i) w + (Pm i).differential u) : Im i × Pm i) :=
  cone_differential_apply (incl i) (w, u)

theorem x0_cyc (i : Q) : (Sm i).differential (x0 i) = 0 := by
  refine (Sm_d i _ _).trans (Prod.ext ?_ ?_)
  · show -(Im i).differential 0 = 0
    rw [map_zero, neg_zero]
  · show closedHom (incl i) 0 + (Pm i).differential _ = 0
    rw [map_zero, zero_add]; exact Subtype.ext (d_ei i)

/-- the augmentation `S_i → ℂ`, `(w, u) ↦ ε_i(u)`, is 0 on the boundaries -/
theorem eps_bnd (i : Q) (y : Sm i) : eps i ((Sm i).differential y : Im i × Pm i).2.1 = 0 := by
  obtain ⟨w, u⟩ := y
  rw [Sm_d]
  show eps i ((closedHom (incl i) w).1 + dG Q u.1) = 0
  rw [map_add, incl_apply, w.2.2, eps_d, add_zero]

theorem Sm_line (i : Q) {z : Sm i} (hz : (Sm i).differential z = 0) : ∃ (c : ℂ) (y : Sm i), z = c • x0 i + (Sm i).differential y := by
  obtain ⟨w, u⟩ := z
  have h1 := (Sm_d i w u).symm.trans hz
  have h2 : (Im i).differential w = 0 := by simpa using congrArg Prod.fst h1
  have h3 : w.1 + dG Q u.1 = 0 := (congrArg (· + dG Q u.1) (incl_apply i w)).symm.trans (congrArg Subtype.val (congrArg Prod.snd h1))
  let u' : Im i := ⟨u.1 - eps i u.1 • ei i, by rw [mul_sub, mul_smul_comm, ei_mul, show ei i * u.1 = u.1 from u.2], by rw [map_sub, map_smul, eps_self, smul_eq_mul, mul_one, sub_self]⟩
  refine ⟨eps i u.1, ((u', 0) : Im i × Pm i), ?_⟩
  refine Eq.trans ?_ (congrArg (fun t : Im i × Pm i => eps i u.1 • ((0, ⟨ei i, ei_mul i⟩) : Im i × Pm i) + t) (Sm_d i u' 0).symm)
  refine Prod.ext ?_ ?_
  · refine Subtype.ext ?_
    show w.1 = eps i u.1 • (0 : Gm Q) + -dG Q (u.1 - eps i u.1 • ei i)
    rw [map_sub, map_smul, d_ei, smul_zero, sub_zero, zero_add]; exact eq_neg_of_add_eq_zero_left h3
  · refine Subtype.ext ?_
    show u.1 = eps i u.1 • ei i + ((closedHom (incl i) u').1 + dG Q 0)
    rw [incl_apply, map_zero, add_zero]
    show u.1 = eps i u.1 • ei i + (u.1 - eps i u.1 • ei i)
    abel

theorem isSm_Sm (i : Q) : IsSm i (Sm i) := by
  refine ⟨x0 i, ?_, x0_cyc i, fun y hy => ?_, fun z hz => ?_, 0, ?_⟩
  · rw [cone_grading]; exact ⟨Submodule.zero_mem _, ei_mem i⟩
  · have := eps_bnd i y
    rw [hy] at this
    exact one_ne_zero ((eps_self i).symm.trans this)
  · exact Sm_line i hz
  · rw [map_zero, add_zero]
    refine Prod.ext ?_ ?_
    · exact smul_zero _
    · exact Subtype.ext (ei_mul i)

variable (Q) in
/-- the simple objects `S_i` of `D` -/
noncomputable def So (i : Q) : DQ Q := ⟨Hof (Sm i), fin_of_isSm (isSm_Sm i), kproj_S i⟩

/-- **(A)** existence -/
theorem isSimpleAt_So (i : Q) : IsSimpleAt i (So Q i) := isSm_Sm i

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Trunc

variable (E : Mdl (gam Q))

/-- the component of degree `p` -/
noncomputable abbrev dec (p : ℤ) (x : E) : E := (DirectSum.decompose E.grading x p : E)

theorem dec_smul {q : ℤ} {c : Gm Q} (hc : c ∈ Gr Q q) (p r : ℤ) (hr : p + q = r) (x : E) : dec E r (op c • x) = op c • dec E p x := by
  subst hr
  exact (DirectSum.map_decompose_shift E.grading E.grading { toFun := fun y => op c • y, map_zero' := smul_zero _, map_add' := smul_add _ } (· + q) (add_left_injective q)
    (fun p y hy => act_mem E (add_comm q p) hc hy) p x).symm

theorem dec_d (p : ℤ) (x : E) : E.differential (dec E p x) = dec E (p + 1) (E.differential x) := E.isCurvedDGRightModule.map_decompose p x

theorem dec_add (p : ℤ) (x y : E) : dec E p (x + y) = dec E p x + dec E p y := by
  unfold dec; rw [DirectSum.decompose_add]; rfl

theorem dec_zero (p : ℤ) : dec E p 0 = 0 := by
  unfold dec; rw [DirectSum.decompose_zero]; rfl

theorem dec_dec (p q : ℤ) (x : E) : dec E q (dec E p x) = if p = q then dec E p x else 0 := by
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same _ (SetLike.coe_mem _)
  · exact DirectSum.decompose_of_mem_ne _ (SetLike.coe_mem _) h

/-- the truncation `τ_{≤ 0} E` as a set of vectors -/
def TS (x : E) : Prop := (∀ p, 0 < p → dec E p x = 0) ∧ E.differential (dec E 0 x) = 0

theorem TS_add {x y : E} (hx : TS E x) (hy : TS E y) : TS E (x + y) :=
  ⟨fun p hp => by rw [dec_add, hx.1 p hp, hy.1 p hp, add_zero], by rw [dec_add, map_add, hx.2, hy.2, add_zero]⟩

theorem TS_zero : TS E 0 := ⟨fun p _ => dec_zero E p, by rw [dec_zero, map_zero]⟩

theorem TS_hom {q : ℤ} {c : Gm Q} (hc : c ∈ Gr Q q) {x : E} (hx : TS E x) : TS E (op c • x) := by
  rcases lt_or_ge 0 q with hq | hq
  · have h0 : op c • x = 0 := by rw [gr_pos hq hc]; exact zero_smul (Gm Q)ᵐᵒᵖ x
    rw [h0]; exact TS_zero E
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [dec_smul E hc (p - q) p (by omega), hx.1 _ (by omega), smul_zero]
  · rw [dec_smul E hc (-q) 0 (by omega)]
    rcases hq.lt_or_eq with hq | rfl
    · rw [hx.1 _ (by omega), smul_zero, map_zero]
    · have h1 : dG Q c = 0 := gr_pos (p := 0 + 1) (by norm_num) ((gam Q).map_mem hc)
      rw [E.isCurvedDGRightModule.leibniz_of_map_eq_zero _ h1, neg_zero, hx.2, smul_zero]

theorem TS_smul (c : Gm Q) {x : E} (hx : TS E x) : TS E (op c • x) := by
  classical
  have h1 : op c • x = ∑ q ∈ (DirectSum.decompose (Gr Q) c).support, op (DirectSum.decompose (Gr Q) c q : Gm Q) • x := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (Gr Q) c]
    rw [Finset.op_sum, Finset.sum_smul]
  rw [h1]
  exact Finset.sum_induction _ (TS E) (fun _ _ => TS_add E) (TS_zero E) fun q _ => TS_hom E (SetLike.coe_mem _) hx

/-- the truncation `τ_{≤ 0} E` as a right submodule -/
def TU : Submodule (Gm Q)ᵐᵒᵖ E where
  carrier := {x | TS E x}
  add_mem' := TS_add E
  zero_mem' := TS_zero E
  smul_mem' c x hx := TS_smul E c.unop hx

theorem TS_dec (q : ℤ) {x : E} (hx : TS E x) : TS E (dec E q x) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [dec_dec]; split_ifs with h
    · subst h; exact hx.1 _ hp
    · rfl
  · rw [dec_dec]; split_ifs with h
    · subst h; exact hx.2
    · exact map_zero _

theorem TS_d {x : E} (hx : TS E x) : TS E (E.differential x) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · have := dec_d E (p - 1) x
    rw [sub_add_cancel] at this
    rw [← this]
    rcases (show 0 ≤ p - 1 by omega).lt_or_eq with h | h
    · rw [hx.1 _ h, map_zero]
    · rw [← h]; exact hx.2
  · have := dec_d E (-1) x
    rw [neg_add_cancel] at this
    rw [← this, sq0]

noncomputable abbrev Tm : Mdl (gam Q) := sub E (TU E) (fun p x hx => TS_dec E p hx) fun x hx => TS_d E hx

/-- the inclusion `τ_{≤ 0} E → E` -/
noncomputable def Tι : Cl (Tm E) E := subι E (TU E) (fun p x hx => TS_dec E p hx) fun x hx => TS_d E hx

theorem Tι_apply (x : Tm E) : closedHom (Tι E) x = x.1 := subι_apply E (TU E) (fun p x hx => TS_dec E p hx) (fun x hx => TS_d E hx) x

theorem TS_low {p : ℤ} (hp : p < 0) {x : E} (hx : x ∈ E.grading p) : TS E x := by
  have h (q : ℤ) (hq : p ≠ q) : dec E q x = 0 := DirectSum.decompose_of_mem_ne _ hx hq
  exact ⟨fun q hq => h q (by omega), by rw [h 0 (by omega), map_zero]⟩

theorem TS_cyc {x : E} (hx : x ∈ E.grading 0) (hd : E.differential x = 0) : TS E x := by
  refine ⟨fun q hq => DirectSum.decompose_of_mem_ne _ hx (by omega), ?_⟩
  rw [show dec E 0 x = x from DirectSum.decompose_of_mem_same _ hx, hd]

/-- if the cohomology of `E` is 0 in the degrees `> 0`, then `τ_{≤ 0} E → E` is a quasi-isomorphism -/
theorem trunc_acyclic (htop : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) :
    Acyclic (gam Q) (Hof (cone (Tι E))) := by
  classical
  refine acyclic_cone _ (fun y hy => ?_) fun x hx w hw => ?_
  · suffices h : ∃ x : E, TS E x ∧ E.differential x = 0 ∧ ∃ w, y = x + E.differential w by
      obtain ⟨x, h1, h2, w, hw⟩ := h
      exact ⟨⟨x, h1⟩, Subtype.ext h2, w, by rw [Tι_apply]; exact hw⟩
    rw [← DirectSum.sum_support_decompose E.grading y]
    refine Finset.sum_induction _ (fun y => ∃ x : E, TS E x ∧ E.differential x = 0 ∧ ∃ w, y = x + E.differential w) ?_ ⟨0, TS_zero E, map_zero _, 0, by rw [map_zero, add_zero]⟩ fun p _ => ?_
    · rintro a b ⟨x, h1, h2, w, rfl⟩ ⟨x', h1', h2', w', rfl⟩
      exact ⟨x + x', TS_add E h1 h1', by rw [map_add, h2, h2', add_zero], w + w', by rw [map_add]; abel⟩
    · have h0 : E.differential (dec E p y) = 0 := by rw [dec_d, hy, dec_zero]
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · exact ⟨dec E p y, TS_low E hp (SetLike.coe_mem _), h0, 0, by rw [map_zero, add_zero]⟩
      · exact ⟨dec E 0 y, TS_cyc E (SetLike.coe_mem _) h0, h0, 0, by rw [map_zero, add_zero]⟩
      · obtain ⟨w, hw⟩ := htop p hp _ (SetLike.coe_mem _) h0
        exact ⟨0, TS_zero E, map_zero _, w, by rw [hw, zero_add]⟩
  · rw [Tι_apply] at hw
    suffices h : ∃ u : E, TS E u ∧ E.differential u = x.1 by
      obtain ⟨u, h1, h2⟩ := h
      exact ⟨⟨u, h1⟩, Subtype.ext h2⟩
    rw [← DirectSum.sum_support_decompose E.grading x.1]
    refine Finset.sum_induction _ (fun y => ∃ u : E, TS E u ∧ E.differential u = y) ?_ ⟨0, TS_zero E, map_zero _⟩ fun p hp => ?_
    · rintro a b ⟨u, h1, rfl⟩ ⟨u', h1', rfl⟩
      exact ⟨u + u', TS_add E h1 h1', map_add _ _ _⟩
    · have hp0 : p ≤ 0 := by
        by_contra hc
        exact (DFinsupp.mem_support_iff.1 hp) (Subtype.ext (x.2.1 p (not_le.1 hc)))
      refine ⟨dec E (p - 1) w, TS_low E (p := p - 1) (by omega) (SetLike.coe_mem _), ?_⟩
      rw [dec_d, sub_add_cancel, ← hw]

end Trunc

/-- the space of `ℂ_i` -/
def Cc (i : Q) : Type := ℂ

noncomputable instance (i : Q) : AddCommGroup (Cc i) := inferInstanceAs (AddCommGroup ℂ)

noncomputable instance (i : Q) : Module ℂ (Cc i) := inferInstanceAs (Module ℂ ℂ)

/-- the element `a` of `Γ` acts on `ℂ_i` by the number `ε_i(a)` -/
noncomputable instance (i : Q) : Module (Gm Q)ᵐᵒᵖ (Cc i) where
  smul c z := eps i c.unop • z
  one_smul z := show eps i 1 • z = z by rw [map_one, one_smul]
  mul_smul a b z := show eps i (b.unop * a.unop) • z = eps i a.unop • eps i b.unop • z by rw [map_mul, mul_comm, mul_smul]
  smul_zero a := smul_zero (eps i a.unop)
  smul_add a x y := smul_add (eps i a.unop) x y
  add_smul a b z := show eps i (a.unop + b.unop) • z = eps i a.unop • z + eps i b.unop • z by rw [map_add, add_smul]
  zero_smul z := show eps i 0 • z = 0 by rw [map_zero, zero_smul]

theorem Cc_smul (i : Q) (c : (Gm Q)ᵐᵒᵖ) (z : Cc i) : c • z = eps i c.unop • z := rfl

instance (i : Q) : IsScalarTower ℂ (Gm Q)ᵐᵒᵖ (Cc i) := ⟨fun r c z => show eps i (r • c.unop) • z = r • eps i c.unop • z by rw [map_smul, smul_assoc]⟩

/-- the pieces of `ℂ_i`: all of it in degree 0 -/
noncomputable def Cgr (i : Q) (p : ℤ) : Submodule ℂ (Cc i) := if p = 0 then ⊤ else ⊥

theorem Cgr_zero (i : Q) (x : Cc i) : x ∈ Cgr i 0 := by unfold Cgr; rw [ite_eq_left rfl]; exact Submodule.mem_top

theorem Cgr_ne (i : Q) {p : ℤ} (hp : p ≠ 0) {x : Cc i} (hx : x ∈ Cgr i p) : x = 0 := by
  unfold Cgr at hx; rwa [ite_eq_right hp, Submodule.mem_bot] at hx

noncomputable instance (i : Q) : DirectSum.Decomposition (Cgr i) where
  decompose' x := DirectSum.of (fun p => Cgr i p) 0 ⟨x, Cgr_zero i x⟩
  left_inv x := DirectSum.coeAddMonoidHom_of (Cgr i) 0 ⟨x, Cgr_zero i x⟩
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact map_zero (DirectSum.of (fun p => Cgr i p) 0)
    | of p x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hp : p = 0
      · subst hp; rfl
      · have h0 : x = 0 := Subtype.ext (Cgr_ne i hp x.2)
        rw [h0, map_zero]; exact map_zero (DirectSum.of (fun p => Cgr i p) 0)
    | add x y hx hy =>
      rw [map_add]
      conv_rhs => rw [← hx, ← hy]
      exact map_add (DirectSum.of (fun p => Cgr i p) 0) ⟨_, Cgr_zero i _⟩ ⟨_, Cgr_zero i _⟩

instance (i : Q) : SetLike.GradedSMul (InternalGrading.ofDecomposition (Gr Q)).opposite.piece (Cgr i) where
  smul_mem {p q a x} ha hx := by
    by_cases hq : q = 0
    · subst hq
      by_cases hp : p = 0
      · subst hp; exact Cgr_zero i _
      · have h1 : a.unop ∈ Gr Q p := by simpa using ((InternalGrading.ofDecomposition (Gr Q)).mem_opposite_piece_iff p a).1 ha
        have h2 : a • x = 0 := by rw [Cc_smul, eps_deg i hp h1, zero_smul]
        rw [h2]; exact Submodule.zero_mem _
    · rw [Cgr_ne i hq hx, smul_zero]; exact Submodule.zero_mem _

noncomputable abbrev Cs (i : Q) : Mdl (gam Q) where
  carrier := Cc i
  grading := Cgr i
  differential := 0
  isCurvedDGRightModule :=
    { isHomogeneous := LinearMap.isHomogeneous_zero _ _ _
      leibniz := fun {q x} hx a => by
        rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, zero_add, Cc_smul]
        exact ((congrArg (q.negOnePow • ·) ((congrArg (· • x) (eps_d i a)).trans (zero_smul ℂ x))).trans (smul_zero _)).symm
      sq_eq := fun x => by
        rw [LinearMap.zero_apply, op_zero, zero_smul] }

/-- the augmentation `S_i → ℂ_i` -/
noncomputable def aug (i : Q) : Cl (Sm i) (Cs i) :=
  closedHomOf (M := Sm i) (N := Cs i)
    { toFun := fun x => (eps i (x : Im i × Pm i).2.1 : ℂ)
      map_add' := fun x y => map_add (eps i) _ _
      map_smul' := fun c x => (map_mul (eps i) (x : Im i × Pm i).2.1 c.unop).trans (mul_comm _ _) }
    (fun p x hx => by
      rw [cone_grading] at hx
      by_cases hp : p = 0
      · subst hp; exact Cgr_zero i _
      · have h1 : eps i (x : Im i × Pm i).2.1 = 0 := eps_deg i hp hx.2
        exact (show eps i (x : Im i × Pm i).2.1 ∈ Cgr i p from h1 ▸ Submodule.zero_mem _))
    fun x => (eps_bnd i x).symm

theorem aug_apply (i : Q) (x : Sm i) : closedHom (aug i) x = (eps i (x : Im i × Pm i).2.1 : ℂ) := by
  unfold aug; exact LinearMap.congr_fun (closedHom_closedHomOf (M := Sm i) (N := Cs i) _ _ _) x

theorem aug_x0 (i : Q) : closedHom (aug i) (x0 i) = (1 : ℂ) := (aug_apply i _).trans (eps_self i)

theorem aug_acyclic (i : Q) : Acyclic (gam Q) (Hof (cone (aug i))) := by
  refine acyclic_cone _ (fun y _ => ⟨(show ℂ from y) • x0 i, ?_, 0, ?_⟩) fun x hx w hw => ?_
  · rw [map_smul, x0_cyc, smul_zero]
  · rw [map_zero, add_zero]
    have h1 : closedHom (aug i) ((show ℂ from y) • x0 i) = (show ℂ from y) • closedHom (aug i) (x0 i) := ((closedHom (aug i)).restrictScalars ℂ).map_smul _ _
    rw [h1, aug_x0]; exact (mul_one (show ℂ from y)).symm
  · obtain ⟨c, y, hy⟩ := Sm_line i hx
    have h1 : closedHom (aug i) x = (c : ℂ) := by
      rw [hy, map_add, show closedHom (aug i) ((Sm i).differential y) = 0 from (aug_apply i _).trans (eps_bnd i y), add_zero,
        show closedHom (aug i) (c • x0 i) = c • closedHom (aug i) (x0 i) from ((closedHom (aug i)).restrictScalars ℂ).map_smul _ _, aug_x0]
      exact mul_one c
    have h2 : c = 0 := h1.symm.trans hw
    exact ⟨y, by rw [hy, h2, zero_smul, zero_add]⟩

section Map

variable (E : Mdl (gam Q)) (i : Q) (φ : E →ₗ[ℂ] ℂ) (hφ : ∀ y, φ (E.differential y) = 0)
  (hq : ∀ (k : Q) (b : i ⟶ k), ∀ z ∈ E.grading 0, E.differential z = 0 → ∃ y, E.differential y = op (ei k) • z)

theorem op0 (x : E) : op (0 : Gm Q) • x = 0 := zero_smul (Gm Q)ᵐᵒᵖ x

theorem arrow_comm {j k : GinzburgQuiver Q} (e : j ⟶ k) (hj : j = i) : (ofArrow e : Gm Q) * ei i = ei (Q := Q) k * ofArrow e := by
  have h1 : ei i = vertexIdempotent ℂ j := congrArg (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) hj.symm
  rw [h1]; exact (arrow_r e).trans (arrow_l (Q := Q) k e rfl).symm

theorem arrow_r0 {j k : GinzburgQuiver Q} (e : j ⟶ k) (hj : j ≠ i) : (ofArrow e : Gm Q) * ei i = 0 := by
  rw [ofArrow_eq_ofPath]; exact ofPath_mul_vertexIdempotent_of_ne (k := ℂ) (Q := GinzburgQuiver Q) ⟨j, k, _⟩ (Ne.symm hj)

/-- the value of the map `τ_{≤ 0} E → ℂ_i`: `x ↦ φ(x_0 e_i)` -/
noncomputable def Fv (x : E) : ℂ := φ (op (ei i) • dec E 0 x)

include hφ hq in
theorem Fv_arrow {x : E} (hx : TS E x) : ∀ {j k : GinzburgQuiver Q} (b : j ⟶ k), Fv E i φ (op (ofArrow b : Gm Q) • x) = 0
  | j, k, .double (.inl a) => by
    have hb : (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) ∈ Gr Q 0 := by
      have := ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) (GinzburgHom.double (Sum.inl a))
      rwa [dgN_inl a] at this
    unfold Fv
    rw [show dec E 0 (op (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) • x) = _ from dec_smul E hb 0 0 (add_zero 0) x, ← mul_smul, ← op_mul]
    by_cases hj : j = i
    · obtain ⟨y, hy⟩ := hq k (hj ▸ a) _ (SetLike.coe_mem _) hx.2
      rw [show (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) * ei i = _ from arrow_comm i _ hj, op_mul, mul_smul, ← hy, ← E.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_double (Sum.inl a)), hφ]
    · rw [show (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) * ei i = 0 from arrow_r0 i _ hj, op0, map_zero]
  | j, k, .double (.inr a) => by
    have hb : (ofArrow (GinzburgHom.double (Sum.inr a)) : Gm Q) ∈ Gr Q (2 - NN) := by
      have := ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) (GinzburgHom.double (Sum.inr a))
      rwa [dgN_inr a] at this
    unfold Fv
    rw [show dec E 0 (op (ofArrow (GinzburgHom.double (Sum.inr a)) : Gm Q) • x) = _ from dec_smul E hb (NN - 2) 0 (by ring) x, hx.1 (NN - 2) (by have := hNN; omega), smul_zero, smul_zero, map_zero]
  | _, _, .loop v => by
    unfold Fv
    rw [show dec E 0 (op (ofArrow (GinzburgHom.loop v) : Gm Q) • x) = _ from dec_smul E (loop_mem v) (NN - 1) 0 (by ring) x, hx.1 (NN - 1) (by have := hNN; omega), smul_zero, smul_zero, map_zero]

include hφ hq in
theorem Fv_smul (c : Gm Q) : ∀ x : E, TS E x → Fv E i φ (op c • x) = eps i c * Fv E i φ x := by
  classical
  have hc : c ∈ Algebra.adjoin ℂ (Set.range (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) ∪ Set.range fun e : Σ a b : GinzburgQuiver Q, a ⟶ b => ofArrow e.2.2) := by
    rw [adjoin_vertexIdempotents_union_arrows]; trivial
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    intro x hx
    rcases hc with ⟨j, rfl⟩ | ⟨⟨j, k, b⟩, rfl⟩
    · unfold Fv
      rw [show dec E 0 (op (vertexIdempotent ℂ j : Gm Q) • x) = _ from dec_smul E (ei_mem (Q := Q) j) 0 0 (add_zero 0) x, ← mul_smul, ← op_mul]
      by_cases hj : j = i
      · have h1 : (vertexIdempotent ℂ j : Gm Q) = ei i := congrArg (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) hj
        have h2 : (vertexIdempotent ℂ j : Gm Q) * ei i = ei i := (congrArg (· * ei i) h1).trans (ei_mul i)
        have h3 : eps i (vertexIdempotent ℂ j) = 1 := (congrArg (eps i) h1).trans (eps_self i)
        rw [h2, h3, one_mul]
      · rw [show (vertexIdempotent ℂ j : Gm Q) * ei i = 0 from vertexIdempotent_mul_vertexIdempotent_of_ne hj, show eps i (vertexIdempotent ℂ j) = 0 from eps_ne (Q := Q) (Ne.symm hj), op0, map_zero, zero_mul]
    · exact (Fv_arrow E i φ hφ hq hx b).trans (by rw [show eps i (ofArrow b) = 0 from eps_arrow i b, zero_mul])
  | algebraMap r =>
    intro x hx
    have h1 : op (algebraMap ℂ (Gm Q) r) • x = r • x := by rw [Algebra.algebraMap_eq_smul_one, op_smul, smul_assoc, op_one, one_smul]
    have h2 : dec E 0 (r • x) = r • dec E 0 x := by unfold dec; rw [DirectSum.decompose_smul]; rfl
    rw [h1, AlgHom.commutes]
    unfold Fv
    rw [h2, smul_comm, map_smul]; rfl
  | add a b _ _ ha hb =>
    intro x hx
    have h1 : Fv E i φ (op a • x + op b • x) = Fv E i φ (op a • x) + Fv E i φ (op b • x) := by unfold Fv; rw [dec_add, smul_add, map_add]
    rw [MulOpposite.op_add, add_smul, h1, ha x hx, hb x hx, map_add, add_mul]
  | mul a b _ _ ha hb =>
    intro x hx
    rw [op_mul, mul_smul, hb _ (TS_smul E a hx), ha x hx, map_mul]; ring

include hφ in
theorem Fv_d (x : E) : Fv E i φ (E.differential x) = 0 := by
  unfold Fv
  have := dec_d E (-1) x
  rw [neg_add_cancel] at this
  rw [← this, ← E.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hφ]

theorem Fv_add (x y : E) : Fv E i φ (x + y) = Fv E i φ x + Fv E i φ y := by unfold Fv; rw [dec_add, smul_add, map_add]

/-- the closed map `τ_{≤ 0} E → ℂ_i` -/
noncomputable def Fm : Cl (Tm E) (Cs i) :=
  closedHomOf (M := Tm E) (N := Cs i)
    { toFun := fun x => (Fv E i φ x.1 : ℂ)
      map_add' := fun x y => Fv_add E i φ _ _
      map_smul' := fun c x => Fv_smul E i φ hφ hq c.unop x.1 x.2 }
    (fun p x hx => by
      by_cases hp : p = 0
      · subst hp; exact Cgr_zero i _
      · have h1 : Fv E i φ x.1 = 0 := by
          unfold Fv
          rw [show dec E 0 x.1 = 0 from DirectSum.decompose_of_mem_ne _ hx hp, smul_zero, map_zero]
        exact (show Fv E i φ x.1 ∈ Cgr i p from h1 ▸ Submodule.zero_mem _))
    fun x => (Fv_d E i φ hφ x.1).symm

theorem Fm_apply (x : Tm E) : closedHom (Fm E i φ hφ hq) x = Fv E i φ x.1 := by
  unfold Fm; exact LinearMap.congr_fun (closedHom_closedHomOf (M := Tm E) (N := Cs i) _ _ _) x

end Map

theorem map_simple (i : Q) {E : Mdl (gam Q)} (hE : KProj (gam Q) (Hof E)) (htop : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z)
    {z₀ : E} (h0 : z₀ ∈ E.grading 0) (hd : E.differential z₀ = 0) (hz : ∀ y, E.differential y ≠ op (ei i) • z₀)
    (hq : ∀ (k : Q) (b : i ⟶ k), ∀ z ∈ E.grading 0, E.differential z = 0 → ∃ y, E.differential y = op (ei k) • z) :
    ∃ g : Cl E (Sm i), ∀ y, (Sm i).differential y ≠ closedHom g z₀ := by
  obtain ⟨φ, hφ, h1⟩ : ∃ φ : E →ₗ[ℂ] ℂ, (∀ y, φ (E.differential y) = 0) ∧ φ (op (ei i) • z₀) ≠ 0 := by
    have h2 : (LinearMap.range E.differential).mkQ (op (ei i) • z₀) ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      rintro ⟨y, hy⟩; exact hz y hy
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ (E ⧸ LinearMap.range E.differential), ψ ((LinearMap.range E.differential).mkQ (op (ei i) • z₀)) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h2 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hc)
    refine ⟨ψ.comp (LinearMap.range E.differential).mkQ, fun y => ?_, hψ⟩
    have h3 : (LinearMap.range E.differential).mkQ (E.differential y) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩
    rw [LinearMap.comp_apply, h3, map_zero]
  obtain ⟨r, hr⟩ := lift (Tι E) (trunc_acyclic E htop) hE (𝟙 _)
  obtain ⟨g, hg⟩ := lift (aug i) (aug_acyclic i) hE (r ≫ Fm E i φ hφ hq)
  refine ⟨g, fun y hy => h1 ?_⟩
  obtain ⟨y1, hy1⟩ := hm_eq hr hd
  obtain ⟨y2, hy2⟩ := hm_eq hg hd
  rw [closedHom_comp, closedHom_id, LinearMap.comp_apply, LinearMap.id_apply, Tι_apply] at hy1
  rw [closedHom_comp, closedHom_comp, LinearMap.comp_apply, LinearMap.comp_apply, ← hy, Fm_apply, hy1, Fv_add, Fv_d E i φ hφ, add_zero,
    show closedHom (aug i) ((Sm i).differential y) = 0 from (aug_apply i _).trans (eps_bnd i y)] at hy2
  have h4 : (0 : ℂ) = Fv E i φ z₀ := hy2.trans (add_zero _)
  rw [h4]; unfold Fv
  rw [show dec E 0 z₀ = z₀ from DirectSum.decompose_of_mem_same _ h0]

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN

section Quiver

universe w

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem d_op (M : Mdl (gam Q)) (i : Q) (x : M) : M.differential (op (ei i) • x) = op (ei i) • M.differential x :=
  M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i)

theorem ei_ne {i k : Q} (h : i ≠ k) : ei i * ei k = 0 := vertexIdempotent_mul_vertexIdempotent_of_ne (k := ℂ) (Q := GinzburgQuiver Q) h

theorem simple_iso {i : Q} (hl : IsEmpty (i ⟶ i)) {M : Mdl (gam Q)} (hM : IsSm i M) (hK : KProj (gam Q) (Hof M)) : ∃ g : Cl M (Sm i), IsIso (Hm g) := by
  obtain ⟨x, hx0, hx, hxn, hline, y0, hy0⟩ := hM
  have hx1 : op (ei i) • x = x + M.differential y0 := hy0
  obtain ⟨g, hg⟩ := map_simple i hK (fun p hp z hz hdz => by
      obtain ⟨c, y, hy⟩ := hline z hdz
      refine ⟨dec M (p - 1) y, ?_⟩
      have h1 : dec M p z = z := DirectSum.decompose_of_mem_same _ hz
      rw [dec_d, sub_add_cancel, ← h1, hy, dec_add, show dec M p (c • x) = 0 from DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ c hx0) (by omega), zero_add]) hx0 hx
    (fun y hy => hxn (y - y0) (by rw [map_sub, hy, hx1]; abel))
    (fun k b z _ hdz => by
      have hk : i ≠ k := fun h => hl.elim (h ▸ b)
      obtain ⟨c, y, hy⟩ := hline z hdz
      refine ⟨op (ei k) • y - c • op (ei k) • y0, ?_⟩
      have h1 : op (ei k) • op (ei i) • x = 0 := by rw [← mul_smul, ← op_mul, ei_ne hk]; exact op0 M x
      have h2 : op (ei k) • x = -(op (ei k) • M.differential y0) := by
        rw [hx1, smul_add] at h1; exact eq_neg_of_add_eq_zero_left h1
      rw [hy, smul_add, smul_comm (op (ei k)) c x, h2, map_sub, d_op, show M.differential (c • op (ei k) • y0) = c • M.differential (op (ei k) • y0) from M.differential.map_smul c _, d_op, smul_neg]; abel)
  refine ⟨g, iso_of_cone g hK (kproj_S i) (acyclic_cone g (fun s hs => ?_) fun z hz w hw => ?_)⟩
  · obtain ⟨c, y, hy⟩ := Sm_line i hs
    obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g x) (by rw [differential_closedHom, hx, map_zero])
    have hc : c' ≠ 0 := by
      rintro rfl
      exact hg y' (by rw [hy', zero_smul, zero_add])
    refine ⟨(c / c') • x, by rw [map_smul, hx, smul_zero], y - (c / c') • y', ?_⟩
    rw [show closedHom g ((c / c') • x) = (c / c') • closedHom g x from ((closedHom g).restrictScalars ℂ).map_smul _ _, hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]
    abel
  · obtain ⟨c, y, hy⟩ := hline z hz
    have h1 : c • closedHom g x = (Sm i).differential (w - closedHom g y) := by
      rw [map_sub, differential_closedHom, ← hw, hy, map_add, show closedHom g (c • x) = c • closedHom g x from ((closedHom g).restrictScalars ℂ).map_smul _ _]; abel
    have hc : c = 0 := by
      by_contra hc
      exact hg (c⁻¹ • (w - closedHom g y)) (by rw [map_smul, ← h1, smul_smul, inv_mul_cancel₀ hc, one_smul])
    exact ⟨y, by rw [hy, hc, zero_smul, zero_add]⟩

/-- **(B)** uniqueness -/
theorem simple_unique {i : Q} (hl : IsEmpty (i ⟶ i)) {S S' : DQ Q} (h : IsSimpleAt i S) (h' : IsSimpleAt i S') : Nonempty (S ≅ S') := by
  obtain ⟨g, hg⟩ := simple_iso hl (M := S.obj.obj) h S.property.2
  obtain ⟨g', hg'⟩ := simple_iso hl (M := S'.obj.obj) h' S'.property.2
  exact dq_iso (X := S) (Y := S') ((asIso (Hm g)).trans (asIso (Hm g')).symm)

/-- the top degree of the cohomology -/
theorem exists_top (M : Mdl (gam Q)) (hM : FinCoh (gam Q) (Hof M)) (h0 : Module.finrank ℂ (Coh M) ≠ 0) :
    ∃ n, (∃ z ∈ M.grading n, M.differential z = 0 ∧ ∀ y, M.differential y ≠ z) ∧ ∀ p, n < p → ∀ z ∈ M.grading p, M.differential z = 0 → ∃ y, M.differential y = z := by
  classical
  have : Module.Finite ℂ (Coh M) := hM
  obtain ⟨V, ⟨s, rfl⟩, hz⟩ := (fin_iff M).1 hM
  have hb (x : M) : ∃ N, ∀ p, N < p → dec M p x = 0 := by
    obtain ⟨N, hN⟩ := (DirectSum.decompose M.grading x).support.exists_le
    refine ⟨N, fun p hp => ?_⟩
    by_contra hc
    exact absurd (hN p (DFinsupp.mem_support_iff.2 fun h => hc (congrArg Subtype.val h))) (not_le.2 hp)
  choose N hN using hb
  obtain ⟨b, hb⟩ := (s.image N).exists_le
  have hV : ∀ v ∈ Submodule.span ℂ (s : Set M), ∀ p, b < p → dec M p v = 0 := fun v hv p hp => by
    induction hv using Submodule.span_induction with
    | mem x hx => exact hN x p ((hb _ (Finset.mem_image_of_mem _ hx)).trans_lt hp)
    | zero => exact dec_zero M p
    | add x y _ _ hx hy => rw [dec_add, hx, hy, add_zero]
    | smul c x _ hx => unfold dec at hx ⊢; rw [DirectSum.decompose_smul]; exact (congrArg (c • ·) hx).trans (smul_zero c)
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ z ∈ M.grading n, M.differential z = 0 ∧ ∀ y, M.differential y ≠ z) ⟨b, fun p ⟨z, h1, h2, h3⟩ => by
      by_contra hc
      obtain ⟨v, hv, y, hy⟩ := hz z h2
      refine h3 (dec M (p - 1) y) ?_
      have h4 : dec M p z = z := DirectSum.decompose_of_mem_same _ h1
      rw [dec_d, sub_add_cancel, ← h4, hy, dec_add, hV v hv p (not_le.1 hc), zero_add]⟩ (by
      obtain ⟨x, hx, hx'⟩ := finrank_pos h0
      by_contra hc
      push Not at hc
      have h1 : ∃ y, M.differential y = x := by
        rw [← DirectSum.sum_support_decompose M.grading x]
        refine Finset.sum_induction _ (fun x => ∃ y, M.differential y = x) ?_ ⟨0, map_zero _⟩ fun p _ => hc p _ (SetLike.coe_mem _) (by rw [dec_d, hx, dec_zero])
        rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
        exact ⟨y + y', map_add _ _ _⟩
      exact hx' _ h1.choose_spec)
  refine ⟨n, hn, fun p hp z h1 h2 => ?_⟩
  by_contra hc
  push Not at hc
  exact absurd (hmax p ⟨z, h1, h2, hc⟩) (not_le.2 hp)

/-- in a finite quiver without oriented circles each non-empty set `U` of nodes has a node without arrows to `U` -/
theorem exists_sink (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {U : Set Q} (hU : U.Nonempty) : ∃ i ∈ U, ∀ k, (i ⟶ k) → k ∉ U := by
  let r (k i : Q) : Prop := ∃ p : Quiver.Path i k, 0 < p.length
  have h1 : IsTrans Q r := ⟨fun a b c ⟨p, hp⟩ ⟨q, hq⟩ => ⟨q.comp p, by rw [Quiver.Path.length_comp]; omega⟩⟩
  have h2 : Std.Irrefl r := ⟨fun a ⟨p, hp⟩ => by rw [hQ a p] at hp; omega⟩
  have h3 : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨i, hi, hm⟩ := h3.has_min U hU
  exact ⟨i, hi, fun k b hk => hm k hk ⟨b.toPath, by simp⟩⟩

theorem sum_ei : (1 : Gm Q) = ∑ j : Q, ei j := by
  let _ : Fintype (GinzburgQuiver Q) := ‹Fintype Q›
  exact one_def (k := ℂ) (Q := GinzburgQuiver Q)

theorem gen_step (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {G : Type w} [AddCommGroup G] {f : DQ Q → G} (hf : IsAddG f) (h0 : ∀ i, f (So Q i) = 0) (m : ℕ)
    (ih : ∀ m' < m, ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m' → f (ofM M m1 m2) = 0)
    {E : Mdl (gam Q)} (e1 : FinCoh (gam Q) (Hof E)) (e2 : KProj (gam Q) (Hof E)) (hE0 : Module.finrank ℂ (Coh E) = m) {z : E} (hEz : z ∈ E.grading 0) (hEd : E.differential z = 0)
    (hEn : ∀ y, E.differential y ≠ z) (hEt : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) : f (ofM E e1 e2) = 0 := by
  classical
  have : Module.Finite ℂ (Coh E) := e1
  obtain ⟨i, ⟨z0, hz0, hdz0, hz0n⟩, hi⟩ := exists_sink hQ (U := {i | ∃ z ∈ E.grading 0, E.differential z = 0 ∧ ∀ y, E.differential y ≠ op (ei i) • z}) (by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hc
    have h2 : ∀ j, ∃ y, E.differential y = op (ei j) • z := fun j => by
      have := hc j
      by_contra h3
      push Not at h3
      exact this ⟨z, hEz, hEd, h3⟩
    choose y hy using h2
    refine hEn (∑ j, y j) ?_
    rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, ← Finset.sum_smul, ← Finset.op_sum, ← sum_ei, op_one, one_smul])
  obtain ⟨g, hg⟩ := map_simple i e2 hEt hz0 hdz0 hz0n (fun k b z hz hdz => by
    by_contra h3
    push Not at h3
    exact hi k b ⟨z, hz, hdz, h3⟩)
  obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g z0) (by rw [differential_closedHom, hdz0, map_zero])
  have hc : c' ≠ 0 := by
    rintro rfl
    exact hg y' (by rw [hy', zero_smul, zero_add])
  obtain ⟨-, hlt⟩ := cone_lt g hdz0 hg (fun s hs => by
    obtain ⟨c, y, hy⟩ := Sm_line i hs
    refine ⟨c / c', y - (c / c') • y', ?_⟩
    rw [hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]; abel)
  have h4 := ih _ (hE0 ▸ hlt) (cone g) (cone_fin g e1 (fin_of_isSm (isSm_Sm i))) (kproj_cone g e2 (kproj_S i)) rfl
  have h5 := add_cone hf g e1 e2 (fin_of_isSm (isSm_Sm i)) (kproj_S i)
  rw [h4, add_zero] at h5
  exact h5.symm.trans (h0 i)

theorem gen_aux (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {G : Type w} [AddCommGroup G] {f : DQ Q → G} (hf : IsAddG f) (h0 : ∀ i, f (So Q i) = 0) (m : ℕ) :
    ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m → f (ofM M m1 m2) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M m1 m2 hm
    have : Module.Finite ℂ (Coh M) := m1
    by_cases h1 : Module.finrank ℂ (Coh M) = 0
    · exact add_zero' hf (dq_zero (X := ofM M m1 m2) (isZero_of m2 (acyclic_of_finrank h1)))
    obtain ⟨n, ⟨z, hz, hdz, hzn⟩, htop⟩ := exists_top M m1 h1
    rw [← add_ofM_shift hf m1 m2 n]
    refine gen_step hQ hf h0 m ih (E := M.shift n) (z := z) (fin_shift m1 n) (kproj_shift m2 n) ((finrank_shift M n).trans hm) ?_ ?_ ?_ ?_
    · rw [shift_grading, zero_add]; exact hz
    · exact (shift_differential_apply M n z).trans (by rw [hdz, smul_zero])
    · exact fun y hy => hzn (((n.negOnePow : ℤˣ) : ℤ) • y) ((sgn M n y).symm.trans hy)
    · intro p hp z hz hdz
      rw [shift_grading] at hz
      obtain ⟨y, hy⟩ := htop (p + n) (by omega) z hz (cyc_shift M n z hdz)
      obtain ⟨y', hy'⟩ := bnd_shift M n y
      exact ⟨y', hy'.trans hy⟩

/-- `S i` is the simple object at the node `i` of the standard heart, for each `i`. (The text of `STABZ.IsSimples`.) -/
def IsSimples (S : Q → DQ Q) : Prop := ∀ i, IsSimpleAt i (S i)

/-- **(C)** generation -/
theorem k0gen (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (S : Q → DQ Q) (hS : IsSimples S) (G : Type w) [AddCommGroup G] (f : DQ Q → G) (hf : IsAddG f) (h0 : ∀ i, f (S i) = 0) (E : DQ Q) : f E = 0 := by
  refine gen_aux hQ hf (fun i => ?_) _ E.obj.obj E.property.1 E.property.2 rfl
  obtain ⟨e⟩ := simple_unique (i := i) ⟨fun b => absurd (hQ i b.toPath) (by simp)⟩ (hS i) (isSimpleAt_So i)
  rw [← add_iso hf e, h0 i]

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN HEART

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the arrow `a` of the Ginzburg quiver -/
abbrev ga {i j : Q} (a : i ⟶ j) : (show GinzburgQuiver Q from i) ⟶ (show GinzburgQuiver Q from j) := GinzburgHom.double (.inl a)

/-- the arrow `a*` of the Ginzburg quiver -/
abbrev gs {i j : Q} (a : i ⟶ j) : (show GinzburgQuiver Q from j) ⟶ (show GinzburgQuiver Q from i) := GinzburgHom.double (.inr a)

/-- the loop `t_i` of the Ginzburg quiver -/
abbrev gt (i : Q) : (show GinzburgQuiver Q from i) ⟶ (show GinzburgQuiver Q from i) := GinzburgHom.loop i

/-- `d t_v = ∑ a a* - ∑ b* b` -/
theorem d_loop_sum (v : Q) : dG Q (ofArrow (gt v)) = (∑ k : Q, ∑ a : (k ⟶ v), (ofArrow (ga a) : Gm Q) * ofArrow (gs a)) - ∑ k : Q, ∑ b : (v ⟶ k), (ofArrow (gs b) : Gm Q) * ofArrow (ga b) := by
  refine (d_loop v).trans ?_
  rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]; rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]; rfl

section Fun

variable {j : Q} {N : Mdl (gam Q)}

def Triv (N : Mdl (gam Q)) : Prop := ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k) (x : N), op (ofArrow e : Gm Q) • x = 0

variable (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N)

include hN

theorem triv_two (y : Gm Q) {j k j' k' : GinzburgQuiver Q} (e : j ⟶ k) (e' : j' ⟶ k') (x : N) : op (ofArrow e * ofArrow e' : Gm Q) • x = 0 := by
  rw [op_mul, mul_smul, hN]

theorem triv_sum {ι : Type} (s : Finset ι) (f : ι → Gm Q) (z : N) (h : ∀ i ∈ s, op (f i) • z = 0) : op (∑ i ∈ s, f i) • z = 0 := by
  rw [Finset.op_sum, Finset.sum_smul, Finset.sum_eq_zero h]

theorem triv_sub (x y : Gm Q) (z : N) (hx : op x • z = 0) (hy : op y • z = 0) : op (x - y) • z = 0 := by
  rw [MulOpposite.op_sub, sub_smul, hx, hy, sub_zero]

theorem triv_de (z : N) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), op (dG Q (ofArrow e)) • z = 0
  | _, _, .double a => (congrArg (fun x : Gm Q => op x • z) (d_double a)).trans (op0 N z)
  | _, _, .loop v => by
    refine (congrArg (fun x : Gm Q => op x • z) (d_loop_sum v)).trans ?_
    exact triv_sub hN _ _ _ (triv_sum hN _ _ _ fun k _ => triv_sum hN _ _ _ fun a _ => triv_two hN 0 _ _ _) (triv_sum hN _ _ _ fun k _ => triv_sum hN _ _ _ fun a _ => triv_two hN 0 _ _ _)

/-- each arrow acts by 0, so `d a` acts by 0 -/
theorem triv_d (x : Gm Q) (z : N) : op (dG Q x) • z = 0 := by
  induction x using induction_linear with
  | zero => rw [map_zero]; exact op0 N z
  | add x y hx hy => rw [map_add, MulOpposite.op_add, add_smul, hx, hy, add_zero]
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, op_smul, smul_assoc]
    obtain ⟨a, b, p⟩ := y
    suffices op (dG Q (ofPath ⟨a, b, p⟩)) • z = 0 by rw [this, smul_zero]
    cases p with
    | nil => rw [← vertexIdempotent_eq_ofPath, show dG Q (vertexIdempotent ℂ a) = 0 from d_ei (Q := Q) a]; exact op0 N z
    | cons p e =>
      rw [← ofArrow_mul_ofPath, (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) e), MulOpposite.op_add, add_smul, op_mul, mul_smul, triv_de hN, smul_zero, zero_add,
        Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, op_smul, smul_assoc, op_mul, mul_smul, hN, smul_zero, smul_zero]

/-- the functional `L` with the values `n e` is 0 on the products of two arrows -/
theorem Kf_two {j k j' k' : GinzburgQuiver Q} (e : j ⟶ k) (e' : j' ⟶ k') : Kf n (ofArrow e * ofArrow e') = 0 := by
  rw [Kf_arrow, op_mul, mul_smul, hN]

theorem Kf_de : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), Kf n (dG Q (ofArrow e)) = 0
  | _, _, .double a => (congrArg (Kf n) (d_double a)).trans (map_zero _)
  | _, _, .loop v => by
    refine (congrArg (Kf n) (d_loop_sum v)).trans ?_
    rw [map_sub, map_sum, map_sum, Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    · rw [map_sum]; exact Finset.sum_eq_zero fun a _ => Kf_two hN n _ _
    · rw [map_sum]; exact Finset.sum_eq_zero fun a _ => Kf_two hN n _ _

/-- the functional is 0 on the boundaries -/
theorem Kf_d (x : Gm Q) : Kf n (dG Q x) = 0 := by
  induction x using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul]
    obtain ⟨a, b, p⟩ := y
    suffices Kf n (dG Q (ofPath ⟨a, b, p⟩)) = 0 by rw [this, smul_zero]
    cases p with
    | nil => rw [← vertexIdempotent_eq_ofPath, show dG Q (vertexIdempotent ℂ a) = 0 from d_ei (Q := Q) a, map_zero]
    | cons p e =>
      have h1 : dG Q (ofArrow e) ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
        refine Submodule.span_mono ?_ (d_arrow_mem e)
        rintro _ ⟨j, k, e, rfl, -⟩; exact ⟨j, k, e, rfl⟩
      rw [← ofArrow_mul_ofPath, (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) e), map_add, Kf_smul n h1, Kf_de hN, smul_zero, zero_add, Units.smul_def, map_zsmul, Kf_arrow,
        op_mul, mul_smul, triv_d hN, smul_zero]

end Fun

/-- the arrows of the Ginzburg quiver -/
abbrev Arr (Q : Type) [Quiver.{0} Q] := Σ j k : GinzburgQuiver Q, (j ⟶ k)

/-- the generator `v_e = (e_i e, 0)` of `S_i` -/
noncomputable def ve (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : Sm i := ((xe i e, 0) : Im i × Pm i)

theorem ve_zero (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (hk : k ≠ i) : ve i e = 0 := Prod.ext (Subtype.ext (arrow_l0 i e hk)) rfl

theorem ve_src (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : op (ei (Q := Q) j) • ve i e = ve i e :=
  Prod.ext (Subtype.ext ((mul_assoc _ _ _).trans (congrArg (ei i * ·) (arrow_r e)))) (smul_zero _)

theorem x0_src (i : Q) : op (ei i) • x0 i = x0 i := Prod.ext (smul_zero _) (Subtype.ext (ei_mul i))

theorem ve_mem (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : ve i e ∈ (Sm i).grading (dgN (Q := Q) e - 1) := by
  rw [cone_grading]
  refine ⟨?_, Submodule.zero_mem _⟩
  have := SetLike.mul_mem_graded (ei_mem i) (ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) e)
  rw [zero_add] at this
  show ei i * ofArrow e ∈ Gr Q _
  rwa [sub_add_cancel]

theorem x0_mem (i : Q) : x0 i ∈ (Sm i).grading 0 := by
  rw [cone_grading]; exact ⟨Submodule.zero_mem _, ei_mem i⟩

theorem Sm_split (i : Q) (w : Im i) (u : Pm i) : (show Sm i from ((w, u) : Im i × Pm i)) = (show Sm i from ((w, 0) : Im i × Pm i)) + op u.1 • x0 i := by
  refine Prod.ext ?_ ?_
  · show w = w + op u.1 • 0
    rw [smul_zero, add_zero]
  · show u = 0 + op u.1 • _
    rw [zero_add]; exact Subtype.ext u.2.symm

/-- a right linear map on `S_i` is given by the values on the generators -/
theorem Sm_form (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) (w : Im i) (u : Pm i) :
    F ((w, u) : Im i × Pm i) = Kf (fun j k e => F (ve i e)) w.1 + op u.1 • F (x0 i) := by
  refine (congrArg F (Sm_split i w u)).trans ((map_add F _ _).trans ?_)
  rw [map_smul]
  congr 1
  let G : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N :=
    { toFun := fun x => Kf (fun j k e => F (ve i e)) x.1
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun c x => Kf_smul _ (IU_le i x.2) c.unop }
  refine sub_eq_zero.1 (I_ext i (F.comp (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)) - G) (T := Ar Q) ?_ w (IU_le i w.2))
  rintro _ ⟨j, k, e, rfl⟩
  refine ⟨(xe i e).2, ?_⟩
  show F (ve i e) - Kf _ (ei i * ofArrow e) = 0
  rw [sub_eq_zero]
  by_cases hk : k = i
  · rw [arrow_l i e hk]
    have h1 := Kf_arrow (fun j k e => F (ve i e)) e 1
    rw [mul_one, mul_one] at h1
    rw [h1, ← map_smul]; exact congrArg F (ve_src i e).symm
  · rw [ve_zero i e hk, arrow_l0 i e hk, map_zero, map_zero]

/-- a right linear map on `S_i` is determined by the values on the generators -/
theorem Sm_ext (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) (h0 : F (x0 i) = 0) (h1 : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), F (ve i e) = 0) (x : Sm i) : F x = 0 := by
  obtain ⟨w, u⟩ := x
  refine (Sm_form i F w u).trans ?_
  have : (fun (j k : GinzburgQuiver Q) (e : j ⟶ k) => F (ve i e)) = fun _ _ _ => 0 := by funext j k e; exact h1 j k e
  rw [this, h0, smul_zero, add_zero]
  have h2 := Kf_smul (N := N) (fun _ _ _ => 0) (IU_le i w.2) 0
  refine I_ext i (F.comp (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i))) (T := Ar Q) ?_ w (IU_le i w.2) |>.symm.trans ?_ |>.symm
  · rintro _ ⟨j, k, e, rfl⟩
    exact ⟨(xe i e).2, h1 j k e⟩
  · refine (Sm_form i F w 0).trans ?_
    rw [this, h0, smul_zero, add_zero]

section Fc

variable (i j : Q) (m : ℤ)

/-- `ℂ_j[m]` -/
noncomputable abbrev Cj : Mdl (gam Q) := (Cs j).shift m

theorem cj_smul (c : Gm Q) (z : Cj j m) : op c • z = eps j c • z := rfl

theorem cj_triv : Triv (Cj j m) := fun k l e x => (cj_smul j m _ x).trans ((congrArg (· • x) (eps_arrow j e)).trans (zero_smul ℂ x))

theorem cj_d (z : Cj j m) : (Cj j m).differential z = 0 := (shift_differential_apply (Cs j) m z).trans (smul_zero _)

theorem cj_mem (z : Cj j m) {p : ℤ} (h : p + m = 0) : z ∈ (Cj j m).grading p := by
  rw [shift_grading, h]; exact Cgr_zero j z

theorem cj_ne {z : Cj j m} {p : ℤ} (h : p + m ≠ 0) (hz : z ∈ (Cj j m).grading p) : z = 0 := by
  rw [shift_grading] at hz; exact Cgr_ne j h hz

/-- the arrows that give maps `S_i → ℂ_j[m]` -/
def gd (t : Arr Q) : Prop := t.1 = j ∧ t.2.1 = i ∧ dgN (Q := Q) t.2.2 = 1 - m

/-- the values of a map `S_i → ℂ_j[m]` on the generators -/
abbrev Vl : Type := ({t : Arr Q // gd i j m t} → ℂ) × ({_u : Unit // i = j ∧ m = 0} → ℂ)

open Classical in
/-- the values on the arrows -/
noncomputable def Vn (v : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Cj j m := if h : gd i j m ⟨k, l, e⟩ then (v.1 ⟨_, h⟩ : ℂ) else (0 : ℂ)

open Classical in
/-- the value at `x_0` -/
noncomputable def V0 (v : Vl i j m) : Cj j m := if h : i = j ∧ m = 0 then (v.2 ⟨(), h⟩ : ℂ) else (0 : ℂ)

theorem Vn_pos (v : Vl i j m) {k l : GinzburgQuiver Q} {e : k ⟶ l} (h : gd i j m ⟨k, l, e⟩) : Vn i j m v k l e = (v.1 ⟨_, h⟩ : ℂ) := dite_eq_left h

theorem Vn_neg (v : Vl i j m) {k l : GinzburgQuiver Q} {e : k ⟶ l} (h : ¬ gd i j m ⟨k, l, e⟩) : Vn i j m v k l e = 0 := dite_eq_right h

theorem V0_pos (v : Vl i j m) (h : i = j ∧ m = 0) : V0 i j m v = (v.2 ⟨(), h⟩ : ℂ) := dite_eq_left h

theorem V0_neg (v : Vl i j m) (h : ¬ (i = j ∧ m = 0)) : V0 i j m v = 0 := dite_eq_right h

theorem Vn_mem (v : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Vn i j m v k l e ∈ (Cj j m).grading (dgN (Q := Q) e - 1) := by
  by_cases h : gd i j m ⟨k, l, e⟩
  · have := h.2.2
    exact cj_mem j m _ (by simp only at this; omega)
  · rw [Vn_neg i j m v h]; exact Submodule.zero_mem _

theorem V0_mem (v : Vl i j m) : V0 i j m v ∈ (Cj j m).grading 0 := by
  by_cases h : i = j ∧ m = 0
  · exact cj_mem j m _ (by omega)
  · rw [V0_neg i j m v h]; exact Submodule.zero_mem _

/-- the right linear map `S_i → ℂ_j[m]` with prescribed values on the generators: `(w, u) ↦ L(w) + y u` -/
noncomputable def FcL (v : Vl i j m) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Cj j m where
  toFun x := Kf (Vn i j m v) (x : Im i × Pm i).1.1 + op (x : Im i × Pm i).2.1 • V0 i j m v
  map_add' x x' := by
    show Kf _ ((x : Im i × Pm i).1.1 + (x' : Im i × Pm i).1.1) + op ((x : Im i × Pm i).2.1 + (x' : Im i × Pm i).2.1) • V0 i j m v = _
    rw [map_add, MulOpposite.op_add, add_smul]; abel
  map_smul' c x := by
    show Kf _ ((x : Im i × Pm i).1.1 * c.unop) + op ((x : Im i × Pm i).2.1 * c.unop) • V0 i j m v = c • _
    rw [Kf_smul _ (IU_le i (x : Im i × Pm i).1.2), op_mul, op_unop, mul_smul, ← smul_add]

theorem FcL_apply (v : Vl i j m) (w : Im i) (u : Pm i) : FcL i j m v ((w, u) : Im i × Pm i) = Kf (Vn i j m v) w.1 + op u.1 • V0 i j m v := rfl

/-- `ε_j` is 0 on `I_i` -/
theorem eps_I {x : Gm Q} (hx : x ∈ IU i) : eps j x = 0 := by
  by_cases h : j = i
  · rw [h]; exact hx.2
  · rw [← hx.1, map_mul, eps_ne h, zero_mul]

theorem FcL_d (v : Vl i j m) (x : Sm i) : FcL i j m v ((Sm i).differential x) = 0 := by
  obtain ⟨w, u⟩ := x
  rw [Sm_d, FcL_apply]
  show Kf _ (-dG Q w.1) + op ((closedHom (incl i) w).1 + dG Q u.1) • V0 i j m v = 0
  rw [map_neg, Kf_d (cj_triv j m), neg_zero, zero_add, incl_apply, MulOpposite.op_add, add_smul, triv_d (cj_triv j m), add_zero, cj_smul, eps_I i j w.2]
  exact zero_smul ℂ _

/-- the closed map `S_i → ℂ_j[m]` with prescribed values on the generators -/
noncomputable def Fc (v : Vl i j m) : Cl (Sm i) (Cj j m) :=
  closedHomOf (M := Sm i) (N := Cj j m) (FcL i j m v) (fun p x hx => by
    obtain ⟨w, u⟩ := x
    rw [cone_grading] at hx
    refine Submodule.add_mem _ ?_ ?_
    · have := Kf_mem (N := Cj j m) (Vn i j m v) (Vn_mem i j m v) (x := w.1) (p := p + 1) hx.1
      rwa [add_neg_cancel_right] at this
    · exact act_mem (Cj j m) (add_zero p) (show u.1 ∈ Gr Q p from hx.2) (V0_mem i j m v)) fun x => (cj_d j m _).trans (FcL_d i j m v x).symm

theorem Fc_apply (v : Vl i j m) (x : Sm i) : closedHom (Fc i j m v) x = FcL i j m v x := by
  unfold Fc; exact LinearMap.congr_fun (closedHom_closedHomOf (M := Sm i) (N := Cj j m) _ _ _) x

/-- the value at `v_e` -/
theorem Fc_ve (v : Vl i j m) {k l : GinzburgQuiver Q} (e : k ⟶ l) : closedHom (Fc i j m v) (ve i e) = Vn i j m v k l e := by
  rw [Fc_apply]
  refine (FcL_apply i j m v (xe i e) 0).trans ?_
  rw [show op ((0 : Pm i).1) • V0 i j m v = 0 from op0 _ _, add_zero]
  show Kf _ (ei i * ofArrow e) = _
  by_cases hl : l = i
  · rw [arrow_l i e hl]
    have h1 := Kf_arrow (Vn i j m v) e 1
    rw [mul_one, mul_one] at h1
    rw [h1]
    by_cases hk : k = j
    · refine (cj_smul j m _ _).trans ?_
      rw [show eps j (vertexIdempotent ℂ k) = 1 from hk ▸ eps_self (Q := Q) k]; exact one_smul ℂ _
    · have : Vn i j m v k l e = 0 := Vn_neg i j m v fun h => hk h.1
      rw [this, smul_zero]
  · have : Vn i j m v k l e = 0 := Vn_neg i j m v fun h => hl h.2.1
    rw [arrow_l0 i e hl, map_zero, this]

theorem Fc_x0 (v : Vl i j m) : closedHom (Fc i j m v) (x0 i) = V0 i j m v := by
  rw [Fc_apply]
  refine (FcL_apply i j m v 0 ⟨ei i, ei_mul i⟩).trans ?_
  show Kf _ 0 + _ = _
  rw [map_zero, zero_add, cj_smul]
  by_cases h : i = j
  · rw [show eps j (ei i) = 1 from h ▸ eps_self i]; exact one_smul ℂ _
  · have : V0 i j m v = 0 := V0_neg i j m v fun h' => h h'.1
    rw [this]; exact smul_zero _

/-- each closed map is one of these -/
theorem Fc_surj (f : Cl (Sm i) (Cj j m)) : ∃ v, Fc i j m v = f := by
  refine ⟨⟨fun t => (closedHom f (ve i t.1.2.2) : Cj j m), fun _ => (closedHom f (x0 i) : Cj j m)⟩, ?_⟩
  apply closedHom_ext
  intro x
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  refine Sm_ext i _ ?_ (fun k l e => ?_) x
  · rw [LinearMap.sub_apply, Fc_x0, sub_eq_zero]
    by_cases h : i = j ∧ m = 0
    · exact V0_pos i j m _ h
    · rw [V0_neg i j m _ h]; symm
      by_cases h1 : i = j
      · exact cj_ne j m (by rw [zero_add]; exact fun h2 => h ⟨h1, h2⟩) (closedHom_mem f (x0_mem i))
      · rw [← x0_src, map_smul, cj_smul, eps_ne (Ne.symm h1)]; exact zero_smul ℂ _
  · rw [LinearMap.sub_apply, Fc_ve, sub_eq_zero]
    by_cases h : gd i j m ⟨k, l, e⟩
    · exact Vn_pos i j m _ h
    · rw [Vn_neg i j m _ h]; symm
      by_cases hl : l = i
      · by_cases hk : k = j
        · refine cj_ne j m (fun h2 => h ⟨hk, hl, ?_⟩) (closedHom_mem f (ve_mem i e))
          show dgN (Q := Q) e = 1 - m
          omega
        · rw [← ve_src, map_smul, cj_smul, show eps j (ei (Q := Q) k) = 0 from eps_ne (Q := Q) (Ne.symm hk)]; exact zero_smul ℂ _
      · rw [ve_zero i e hl, map_zero]

/-- a right linear map `S_i → ℂ_j` is 0 on the boundaries -/
theorem K_d (K : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Cj j m) (x : Sm i) : K ((Sm i).differential x) = 0 := by
  obtain ⟨w, u⟩ := x
  rw [Sm_d]
  refine (Sm_form i K _ _).trans ?_
  show Kf _ (-dG Q w.1) + op ((closedHom (incl i) w).1 + dG Q u.1) • K (x0 i) = 0
  rw [map_neg, Kf_d (cj_triv j m), neg_zero, zero_add, incl_apply, MulOpposite.op_add, add_smul, triv_d (cj_triv j m), add_zero, cj_smul, eps_I i j w.2]
  exact zero_smul ℂ _

/-- a closed map `S_i → ℂ_j[m]` that is homotopic to 0 is 0 -/
theorem Hm_inj {f g : Cl (Sm i) (Cj j m)} (h : Hm f = Hm g) : f = g := by
  obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 h
  apply closedHom_ext
  intro x
  have h1 := hk x
  rw [cj_d, K_d, add_zero] at h1
  exact sub_eq_zero.1 h1

theorem Fc_inj {v v' : Vl i j m} (h : Fc i j m v = Fc i j m v') : v = v' := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · have h1 := congrArg (fun f => closedHom f (ve i t.1.2.2)) h
    simp only [Fc_ve] at h1
    exact (Vn_pos i j m v t.2).symm.trans (h1.trans (Vn_pos i j m v' t.2))
  · have h1 := congrArg (fun f => closedHom f (x0 i)) h
    simp only [Fc_x0] at h1
    exact (V0_pos i j m v t.2).symm.trans (h1.trans (V0_pos i j m v' t.2))

theorem Vn_add (v v' : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Vn i j m (v + v') k l e = Vn i j m v k l e + Vn i j m v' k l e := by
  by_cases h : gd i j m ⟨k, l, e⟩
  · rw [Vn_pos i j m _ h, Vn_pos i j m _ h, Vn_pos i j m _ h]; rfl
  · rw [Vn_neg i j m _ h, Vn_neg i j m _ h, Vn_neg i j m _ h, add_zero]

theorem V0_add (v v' : Vl i j m) : V0 i j m (v + v') = V0 i j m v + V0 i j m v' := by
  by_cases h : i = j ∧ m = 0
  · rw [V0_pos i j m _ h, V0_pos i j m _ h, V0_pos i j m _ h]; rfl
  · rw [V0_neg i j m _ h, V0_neg i j m _ h, V0_neg i j m _ h, add_zero]

theorem Vn_smul (c : ℂ) (v : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Vn i j m (c • v) k l e = c • Vn i j m v k l e := by
  by_cases h : gd i j m ⟨k, l, e⟩
  · rw [Vn_pos i j m _ h, Vn_pos i j m _ h]; rfl
  · rw [Vn_neg i j m _ h, Vn_neg i j m _ h, smul_zero]

theorem V0_smul (c : ℂ) (v : Vl i j m) : V0 i j m (c • v) = c • V0 i j m v := by
  by_cases h : i = j ∧ m = 0
  · rw [V0_pos i j m _ h, V0_pos i j m _ h]; rfl
  · rw [V0_neg i j m _ h, V0_neg i j m _ h, smul_zero]

theorem cl_ext {f g : Cl (Sm i) (Cj j m)} (h0 : closedHom f (x0 i) = closedHom g (x0 i)) (h1 : ∀ (k l : GinzburgQuiver Q) (e : k ⟶ l), closedHom f (ve i e) = closedHom g (ve i e)) : f = g := by
  apply closedHom_ext
  intro x
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  exact Sm_ext i _ (sub_eq_zero.2 h0) (fun k l e => sub_eq_zero.2 (h1 k l e)) x

/-- **the maps `S_i → ℂ_j[m]` of the homotopy category are given by the values on the generators** -/
noncomputable def Le : Vl i j m ≃ₗ[ℂ] (Hof (Sm i) ⟶ Hof (Cj j m)) :=
  LinearEquiv.ofBijective
    { toFun := fun v => Hm (Fc i j m v)
      map_add' := fun v v' => by
        have : Fc i j m (v + v') = Fc i j m v + Fc i j m v' := by
          refine cl_ext i j m ?_ fun k l e => ?_
          · rw [closedHom_add, LinearMap.add_apply, Fc_x0, Fc_x0, Fc_x0, V0_add]
          · rw [closedHom_add, LinearMap.add_apply, Fc_ve, Fc_ve, Fc_ve, Vn_add]
        rw [this]; exact (dgClosedToHomotopy ℂ).map_add
      map_smul' := fun c v => by
        have : Fc i j m (c • v) = c • Fc i j m v := by
          refine cl_ext i j m ?_ fun k l e => ?_
          · rw [closedHom_smul, LinearMap.smul_apply, Fc_x0, Fc_x0, V0_smul]
          · rw [closedHom_smul, LinearMap.smul_apply, Fc_ve, Fc_ve, Vn_smul]
        rw [this]; exact (dgClosedToHomotopy ℂ).map_smul _ _ }
    ⟨fun v v' h => Fc_inj i j m (Hm_inj i j m h), fun f => by
      obtain ⟨g, rfl⟩ := rep f
      obtain ⟨v, rfl⟩ := Fc_surj i j m g
      exact ⟨v, rfl⟩⟩

end Fc

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN HEART

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the maps `S_i → S_j[m]` are given by the values on the generators, after the augmentation of `S_j` -/
noncomputable def Lh (i j : Q) (m : ℤ) : (Hof (Sm i) ⟶ (Hof (Sm j))⟦m⟧) ≃ₗ[ℂ] Vl i j m := (compE (kproj_S i) (aug j) (aug_acyclic j) m).trans (Le i j m).symm

/-- the generators of the maps `S_i → S_j[m]` in the nonzero degrees: the arrows `j → i` in degree 1, the arrows `i → j` in degree `N - 1`, the loop in degree `N` -/
def ixf (i j : Q) (m : ℤ) : ({_a : j ⟶ i // m = 1} ⊕ {_b : i ⟶ j // m = NN - 1}) ⊕ {_u : Unit // i = j ∧ m = NN} → {t : Arr Q // gd i j m t}
  | .inl (.inl a) => ⟨⟨j, i, ga a.1⟩, rfl, rfl, by have := a.2; show dgN (ga a.1) = 1 - m; rw [dgN_inl]; omega⟩
  | .inl (.inr b) => ⟨⟨j, i, gs b.1⟩, rfl, rfl, by have := b.2; show dgN (gs b.1) = 1 - m; rw [dgN_inr]; omega⟩
  | .inr u => ⟨⟨i, i, gt i⟩, u.2.1, rfl, by have := u.2.2; show dgN (gt i) = 1 - m; rw [dgN_loop]; omega⟩

theorem ixf_bij (i j : Q) (m : ℤ) : Function.Bijective (ixf i j m) := by
  have hN := hNN
  constructor
  · rintro ((⟨a, ha⟩ | ⟨b, hb⟩) | ⟨u, hu⟩) ((⟨a', ha'⟩ | ⟨b', hb'⟩) | ⟨u', hu'⟩) h
    all_goals try omega
    · have h1 : ga a = ga a' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)).2
      cases h1; rfl
    · have h1 : gs b = gs b' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)).2
      cases h1; rfl
    · rfl
  · rintro ⟨⟨k, l, e⟩, rfl, rfl, he⟩
    match k, l, e, he with
    | _, _, .double (.inl a), he => exact ⟨.inl (.inl ⟨a, by have : dgN (ga a) = 1 - m := he; rw [dgN_inl] at this; omega⟩), rfl⟩
    | _, _, .double (.inr a), he => exact ⟨.inl (.inr ⟨a, by have : dgN (gs a) = 1 - m := he; rw [dgN_inr] at this; omega⟩), rfl⟩
    | _, _, .loop v, he => exact ⟨.inr ⟨(), rfl, by have : dgN (gt v) = 1 - m := he; rw [dgN_loop] at this; omega⟩, rfl⟩

/-- the number of the generators of `Hom(S_i, S_j[m])`: `δ_ij`, `#(j → i)`, `#(i → j)`, `δ_ij` for `m = 0, 1, N - 1, N` -/
def nh [DecidableEq Q] (i j : Q) (m : ℤ) : ℕ := (if m = 1 then Fintype.card (j ⟶ i) else 0) + (if m = NN - 1 then Fintype.card (i ⟶ j) else 0) + if i = j ∧ (m = 0 ∨ m = NN) then 1 else 0

theorem fin_V (i j : Q) (m : ℤ) : Module.Finite ℂ (Vl i j m) ∧ ∀ [DecidableEq Q], Module.finrank ℂ (Vl i j m) = nh i j m := by
  classical
  have h1 : Fintype {t : Arr Q // gd i j m t} := Fintype.ofBijective _ (ixf_bij i j m)
  refine ⟨inferInstance, ?_⟩
  intro hd
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ← Fintype.card_of_bijective (ixf_bij i j m), Fintype.card_sum, Fintype.card_sum]
  unfold nh
  have h2 (X : Type) [Fintype X] (p : Prop) [Decidable p] [Fintype {_x : X // p}] : Fintype.card {_x : X // p} = if p then Fintype.card X else 0 := by
    split_ifs with hp
    · exact Fintype.card_congr ⟨Subtype.val, fun x => ⟨x, hp⟩, fun _ => rfl, fun _ => rfl⟩
    · exact Fintype.card_eq_zero_iff.2 ⟨fun x => hp x.2⟩
  rw [h2, h2, h2, h2, Fintype.card_unit]
  by_cases h3 : i = j <;> by_cases h4 : m = 0 <;> by_cases h5 : m = NN <;> have := hNN <;> simp_all

theorem fin_S (i j : Q) (m : ℤ) : Module.Finite ℂ (Hof (Sm i) ⟶ (Hof (Sm j))⟦m⟧) := by
  have := (fin_V i j m).1
  exact Module.Finite.equiv (Lh i j m).symm

theorem dim_S [DecidableEq Q] (i j : Q) (m : ℤ) : Module.finrank ℂ (Hof (Sm i) ⟶ (Hof (Sm j))⟦m⟧) = nh i j m := (Lh i j m).finrank_eq.trans (fin_V i j m).2

theorem fin_So (i j : Q) (m : ℤ) : Module.Finite ℂ (So Q i ⟶ (So Q j)⟦m⟧) := by
  have : Module.Finite ℂ ((So Q i).obj ⟶ (So Q j).obj⟦m⟧) := fin_S i j m
  exact Module.Finite.equiv (dqHom (So Q i) (So Q j) m).symm

/-- **the dimensions of the spaces `Hom(S_i, S_j[m])`** -/
theorem dim_So [DecidableEq Q] (i j : Q) (m : ℤ) : Module.finrank ℂ (So Q i ⟶ (So Q j)⟦m⟧) = nh i j m := (dqHom (So Q i) (So Q j) m).finrank_eq.trans (dim_S i j m)

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN HEART

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem form_d (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) (w : Im i) (u : Pm i) :
    F ((Sm i).differential ((w, u) : Im i × Pm i)) = op (w.1 + dG Q u.1) • F (x0 i) - Kf (fun j k e => F (ve i e)) (dG Q w.1) := by
  rw [Sm_d]
  refine (Sm_form i F _ _).trans ?_
  show Kf _ (-dG Q w.1) + op ((closedHom (incl i) w).1 + dG Q u.1) • F (x0 i) = _
  rw [map_neg, incl_apply, neg_add_eq_sub]

/-- the value of a right linear map at `d v_e` -/
theorem form_de (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) {k l : GinzburgQuiver Q} (e : k ⟶ l) (hl : l = i) :
    F ((Sm i).differential (ve i e)) = op (ofArrow e : Gm Q) • F (x0 i) - Kf (fun j k e => F (ve i e)) (dG Q (ofArrow e)) := by
  have h1 := form_d i F (xe i e) 0
  have h2 : (xe i e).1 = ofArrow e := arrow_l i e hl
  rw [h2] at h1
  have h3 : (ofArrow e : Gm Q) + dG Q ((0 : Pm i).1) = ofArrow e := (congrArg (_ + ·) (map_zero (dG Q))).trans (add_zero _)
  rw [h3] at h1
  exact h1

theorem Kf_pair {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) {k l k' : GinzburgQuiver Q} (e : k ⟶ l) (e' : k' ⟶ k) : Kf n (ofArrow e * ofArrow e') = op (ofArrow e' : Gm Q) • n k l e := by
  rw [Kf_arrow]
  exact congrArg (fun x : Gm Q => op x • n k l e) (arrow_l (Q := Q) k e' rfl)

/-- the value of a right linear map at `d v_t`, for the loop `t = t_i` -/
theorem Kf_dt (i : Q) {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) :
    Kf n (dG Q (ofArrow (gt i))) = ((∑ k : Q, ∑ a : (k ⟶ i), op (ofArrow (gs a) : Gm Q) • n _ _ (ga a)) - ∑ k : Q, ∑ b : (i ⟶ k), op (ofArrow (ga b) : Gm Q) • n _ _ (gs b)) := by
  rw [d_loop_sum, map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Kf_pair n (ga a) (gs a)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Kf_pair n (gs a) (ga a)

theorem Kf_right {N : Mdl (gam Q)} (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (u : Gm Q) {k l : Q} (e : (show GinzburgQuiver Q from k) ⟶ (show GinzburgQuiver Q from l)) :
    Kf n (u * ofArrow e) = eps l u • Kf n (ofArrow e) := by
  have h1 : u = (u - ∑ j : Q, eps j u • ei j) + ∑ j : Q, eps j u • ei j := by abel
  conv_lhs => rw [h1]
  rw [add_mul, map_add, Kf_smul n (gen u), hN, zero_add, Finset.sum_mul, map_sum, Finset.sum_eq_single l (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [smul_mul_assoc, map_smul, arrow_l l e rfl]
  · rw [smul_mul_assoc, map_smul, arrow_l0 j e (Ne.symm hj), map_zero, smul_zero]

variable (i j : Q) (m : ℤ)

/-- a functional on the second component of `S_j` -/
noncomputable def Psi {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) : Sm j →+ N where
  toFun x := Kf n (x : Im j × Pm j).2.1
  map_zero' := map_zero _
  map_add' x y := map_add (Kf n) _ _

theorem Psi_smul {N : Mdl (gam Q)} (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) {k l : Q} (e : (show GinzburgQuiver Q from k) ⟶ (show GinzburgQuiver Q from l)) (x : Sm j) :
    Psi j n (op (ofArrow e : Gm Q) • x) = eps l (x : Im j × Pm j).2.1 • Kf n (ofArrow e) := Kf_right hN n _ e

theorem Psi_d {N : Mdl (gam Q)} (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (x : Sm j) : Psi j n ((Sm j).differential x) = Kf n (x : Im j × Pm j).1.1 := by
  obtain ⟨w, u⟩ := x
  refine (congrArg (Psi j n) (Sm_d j w u)).trans ?_
  show Kf n ((closedHom (incl j) w).1 + dG Q u.1) = Kf n w.1
  rw [map_add, Kf_d hN, add_zero, incl_apply]

/-- a right linear map `S_i → S_j` that is `±` compatible with the differentials -/
theorem prod_formula' (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm j) (hF : ∀ x, m.negOnePow • (Sm j).differential (F x) = F ((Sm i).differential x)) {N : Mdl (gam Q)} (hN : Triv N)
    (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) :
    m.negOnePow • Kf n (F (ve i (gt i)) : Im j × Pm j).1.1 = eps i (F (x0 i) : Im j × Pm j).2.1 • Kf n (ofArrow (gt i))
      - ((∑ k : Q, ∑ a : (k ⟶ i), eps k (F (ve i (ga a)) : Im j × Pm j).2.1 • Kf n (ofArrow (gs a)))
        - ∑ k : Q, ∑ b : (i ⟶ k), eps k (F (ve i (gs b)) : Im j × Pm j).2.1 • Kf n (ofArrow (ga b))) := by
  have h2 := congrArg (Psi j n) ((hF (ve i (gt i))).trans (form_de i F (gt i) rfl))
  rw [Kf_dt, Units.smul_def, map_zsmul, Psi_d j hN, map_sub, map_sub, map_sum, map_sum, Psi_smul j hN n (gt i)] at h2
  refine (Units.smul_def _ _).trans (h2.trans ?_)
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Psi_smul j hN n (gs a) _
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Psi_smul j hN n (ga a) _

theorem Kf_Vn (v : Vl i j m) {k l : GinzburgQuiver Q} (e : k ⟶ l) : Kf (Vn i j m v) (ofArrow e) = Vn i j m v k l e := by
  have h1 := Kf_arrow (Vn i j m v) e 1
  rw [mul_one, mul_one] at h1
  rw [h1]
  by_cases hk : k = j
  · refine (cj_smul j m _ _).trans ?_
    rw [show eps j (vertexIdempotent ℂ k) = 1 from hk ▸ eps_self (Q := Q) k]; exact one_smul ℂ _
  · have : Vn i j m v k l e = 0 := Vn_neg i j m v fun h => hk h.1
    rw [this, smul_zero]

open Classical in
/-- the values 1 at the arrow `t₀` and 0 at the other generators -/
noncomputable def sgl (t₀ : Arr Q) : Vl i j m := (fun t => if t.1 = t₀ then 1 else 0, 0)

theorem sgl_eq {t₀ : Arr Q} (h0 : gd i j m t₀) : Vn i j m (sgl i j m t₀) t₀.1 t₀.2.1 t₀.2.2 = (1 : ℂ) := (Vn_pos i j m _ h0).trans (ite_eq_left rfl)

theorem sgl_ne {t₀ : Arr Q} {k l : GinzburgQuiver Q} {e : k ⟶ l} (h : (⟨k, l, e⟩ : Arr Q) ≠ t₀) : Vn i j m (sgl i j m t₀) k l e = 0 := by
  by_cases h1 : gd i j m ⟨k, l, e⟩
  · exact (Vn_pos i j m _ h1).trans (ite_eq_right h)
  · exact Vn_neg i j m _ h1

theorem sgl_0 (t₀ : Arr Q) : V0 i j m (sgl i j m t₀) = 0 := by
  by_cases h1 : i = j ∧ m = 0
  · exact V0_pos i j m _ h1
  · exact V0_neg i j m _ h1

/-- a functional on `S_j` as a closed map `S_j[m] → ℂ_i[N]` -/
noncomputable def Gs (v : Vl j i (NN - m)) : Cl ((Sm j).shift m) (Cj i NN) :=
  closedHomOf (M := (Sm j).shift m) (N := Cj i NN) (FcL j i (NN - m) v) (fun p x hx => by
    rw [shift_grading] at hx ⊢
    have h1 : FcL j i (NN - m) v x ∈ (Cj i (NN - m)).grading (p + m) := by
      rw [← Fc_apply]; exact closedHom_mem (Fc j i (NN - m) v) (show (show Sm j from x) ∈ (Sm j).grading (p + m) from hx)
    rw [shift_grading, add_assoc, add_sub_cancel] at h1
    exact h1) fun x => by
    refine (cj_d i NN _).trans ?_
    refine Eq.symm ((congrArg (FcL j i (NN - m) v) (shift_differential_apply (Sm j) m x)).trans ?_)
    rw [Units.smul_def, map_zsmul, FcL_d, smul_zero]

theorem Gs_apply (v : Vl j i (NN - m)) (x : Sm j) : closedHom (Gs i j m v) x = Kf (Vn j i (NN - m) v) (x : Im j × Pm j).1.1 + op (x : Im j × Pm j).2.1 • V0 j i (NN - m) v := by
  unfold Gs; exact LinearMap.congr_fun (closedHom_closedHomOf (M := (Sm j).shift m) (N := Cj i NN) _ _ _) x

/-- `S_j[m] → ℂ_j[m]` -/
noncomputable def augs : Cl ((Sm j).shift m) (Cj j m) := (closedShiftFunctor m).map (aug j)

theorem augs_apply (x : Sm j) : closedHom (augs j m) x = (eps j (x : Im j × Pm j).2.1 : ℂ) :=
  (LinearMap.congr_fun (closedHom_closedShiftFunctor_map m (aug j)) x).trans (aug_apply j x)

theorem Hm_augs : Hm (augs j m) = (Hm (aug j))⟦m⟧' := (homotopyShiftFunctor_map_quotient m (aug j)).symm

/-- the arrows of different types are different -/
theorem ga_inj {i j : Q} {a a' : i ⟶ j} (h : (⟨i, j, ga a⟩ : Arr Q) = ⟨i, j, ga a'⟩) : a = a' := by
  have h1 : ga a = ga a' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  cases h1; rfl

theorem gs_inj {i j : Q} {a a' : i ⟶ j} (h : (⟨j, i, gs a⟩ : Arr Q) = ⟨j, i, gs a'⟩) : a = a' := by
  have h1 : gs a = gs a' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  cases h1; rfl

theorem deg_ne {t t' : Arr Q} (h : dgN (Q := Q) t.2.2 ≠ dgN (Q := Q) t'.2.2) : t ≠ t' := fun e => h (e ▸ rfl)

theorem dga {i j : Q} (a : i ⟶ j) : dgN (Q := Q) (ga a) = 0 := dgN_inl a

theorem dgs {i j : Q} (a : i ⟶ j) : dgN (Q := Q) (gs a) = 2 - NN := dgN_inr a

theorem dgt (i : Q) : dgN (Q := Q) (gt i) = 1 - NN := dgN_loop i

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES DN HEART

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the values of `f` on the generators, after the augmentation, do not all vanish if `f` is not homotopic to 0 -/
theorem exists_val {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (hf : Hm f ≠ 0) (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm j) (hF : ∀ x, F x = closedHom f x) :
    (i = j ∧ m = 0 ∧ eps j (F (x0 i) : Im j × Pm j).2.1 ≠ 0) ∨ (∃ a : j ⟶ i, m = 1 ∧ eps j (F (ve i (ga a)) : Im j × Pm j).2.1 ≠ 0) ∨
      (∃ b : i ⟶ j, m = NN - 1 ∧ eps j (F (ve i (gs b)) : Im j × Pm j).2.1 ≠ 0) ∨ (i = j ∧ m = NN ∧ eps j (F (ve i (gt i)) : Im j × Pm j).2.1 ≠ 0) := by
  have h1 : Hm (f ≫ augs j m) ≠ 0 := fun h => hf ((comp_bij (kproj_S i) (aug j) (aug_acyclic j) m).1 (by
    show Hm f ≫ (Hm (aug j))⟦m⟧' = 0 ≫ (Hm (aug j))⟦m⟧'
    rw [zero_comp, ← Hm_augs]; exact ((dgClosedToHomotopy ℂ).map_comp _ _).symm.trans h))
  obtain ⟨w, hw⟩ := Fc_surj i j m (f ≫ augs j m)
  have hv : ∀ x, closedHom (Fc i j m w) x = (eps j (F x : Im j × Pm j).2.1 : ℂ) := fun x => by
    rw [hw, closedHom_comp, LinearMap.comp_apply, ← hF, augs_apply]
  have h2 : closedHom (Fc i j m w) (x0 i) ≠ 0 ∨ ∃ (k l : GinzburgQuiver Q) (e : k ⟶ l), closedHom (Fc i j m w) (ve i e) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h3 : Fc i j m w = 0 := cl_ext i j m (by rw [hc.1, closedHom_zero]; rfl) fun k l e => by rw [hc.2, closedHom_zero]; rfl
    exact h1 (by rw [← hw, h3]; exact (dgClosedToHomotopy ℂ).map_zero _ _)
  rcases h2 with h2 | ⟨k, l, e, h2⟩
  · have h3 : i = j ∧ m = 0 := by
      by_contra h; exact h2 ((Fc_x0 i j m w).trans (V0_neg i j m w h))
    exact .inl ⟨h3.1, h3.2, fun h => h2 ((hv _).trans h)⟩
  · have h3 : gd i j m ⟨k, l, e⟩ := by
      by_contra h; exact h2 ((Fc_ve i j m w e).trans (Vn_neg i j m w h))
    obtain ⟨y, hy⟩ := (ixf_bij i j m).2 ⟨_, h3⟩
    match y, hy with
    | .inl (.inl a), hy =>
      cases congrArg Subtype.val hy
      exact .inr (.inl ⟨a.1, a.2, fun h => h2 ((hv _).trans h)⟩)
    | .inl (.inr b), hy =>
      cases congrArg Subtype.val hy
      exact .inr (.inr (.inl ⟨b.1, b.2, fun h => h2 ((hv _).trans h)⟩))
    | .inr u, hy =>
      cases congrArg Subtype.val hy
      exact .inr (.inr (.inr ⟨u.2.1, u.2.2, fun h => h2 ((hv _).trans h)⟩))

/-- the underlying right linear map of a closed map to a shift -/
noncomputable def ul {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm j := (show Sm i →ₗ[(Gm Q)ᵐᵒᵖ] ((Sm j).shift m) from closedHom f)

theorem ul_d {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (x : Sm i) : m.negOnePow • (Sm j).differential (ul f x) = ul f ((Sm i).differential x) :=
  (shift_differential_apply (Sm j) m (closedHom f x)).symm.trans (differential_closedHom f x)

theorem key_ne {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (v : Vl j i (NN - m)) (hv : V0 j i (NN - m) v = 0)
    (h : (eps i (ul f (x0 i) : Im j × Pm j).2.1 • Vn j i (NN - m) v _ _ (gt i)
      - ((∑ k : Q, ∑ a : (k ⟶ i), eps k (ul f (ve i (ga a)) : Im j × Pm j).2.1 • Vn j i (NN - m) v _ _ (gs a))
        - ∑ k : Q, ∑ b : (i ⟶ k), eps k (ul f (ve i (gs b)) : Im j × Pm j).2.1 • Vn j i (NN - m) v _ _ (ga b)) : Cj i (NN - m)) ≠ 0) :
    closedHom (Gs i j m v) (closedHom f (ve i (gt i))) ≠ 0 := by
  have h1 := prod_formula' i j m (ul f) (ul_d f) (cj_triv i (NN - m)) (Vn j i (NN - m) v)
  simp only [Kf_Vn] at h1
  rw [← h1] at h
  intro h0
  have h2 : Kf (Vn j i (NN - m) v) (ul f (ve i (gt i)) : Im j × Pm j).1.1 = 0 := by
    refine Eq.trans ?_ ((Gs_apply i j m v (ul f (ve i (gt i)))).symm.trans h0)
    rw [hv, smul_zero, add_zero]
  exact h (by rw [h2, smul_zero])

/-- **the product is not 0** (step 2 of the plan): for each closed map `f : S_i → S_j[m]` that is not homotopic to 0 there is a closed map `g : S_j[m] → ℂ_i[N]` with `g(f(v_t)) ≠ 0` -/
theorem nondeg_cl {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (hf : Hm f ≠ 0) : ∃ g : Cl ((Sm j).shift m) (Cj i NN), closedHom g (closedHom f (ve i (gt i))) ≠ 0 := by
  classical
  rcases exists_val f hf (ul f) fun _ => rfl with ⟨rfl, rfl, h⟩ | ⟨a, rfl, h⟩ | ⟨b, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · refine ⟨_, key_ne f (sgl i i (NN - 0) ⟨i, i, gt i⟩) (sgl_0 _ _ _ _) ?_⟩
    have h1 : Vn i i (NN - 0) (sgl i i (NN - 0) ⟨i, i, gt i⟩) _ _ (gt i) = (1 : ℂ) := sgl_eq i i (NN - 0) (t₀ := ⟨i, i, gt i⟩) ⟨rfl, rfl, (dgt i).trans (by ring)⟩
    rw [h1, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_]
    · exact fun h0 => h (by simp only [sub_zero] at h0; exact (mul_one _).symm.trans h0)
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dga, dgt]; have := hNN; omega)), smul_zero]
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dgs, dgt]; have := hNN; omega)), smul_zero]
  · refine ⟨_, key_ne f (sgl j i (NN - 1) ⟨i, j, gs a⟩) (sgl_0 _ _ _ _) ?_⟩
    have h1 : Vn j i (NN - 1) (sgl j i (NN - 1) ⟨i, j, gs a⟩) _ _ (gs a) = (1 : ℂ) := sgl_eq j i (NN - 1) (t₀ := ⟨i, j, gs a⟩) ⟨rfl, rfl, (dgs a).trans (by ring)⟩
    have h2 : Vn j i (NN - 1) (sgl j i (NN - 1) ⟨i, j, gs a⟩) _ _ (gt i) = 0 := sgl_ne _ _ _ (deg_ne (by rw [dgs, dgt]; have := hNN; omega))
    rw [h2, Finset.sum_eq_single j (fun k _ hk => Finset.sum_eq_zero fun a' _ => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single a (fun a' _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h), h1, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_]
    · exact fun h0 => h (by rw [smul_zero, sub_zero, zero_sub, neg_eq_zero] at h0; exact (mul_one _).symm.trans h0)
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dga, dgs]; have := hNN; omega)), smul_zero]
    · rw [sgl_ne _ _ _ (fun h => ha (gs_inj h)), smul_zero]
    · rw [sgl_ne _ _ _ (fun h => hk (congrArg (fun t : Arr Q => t.2.1) h)), smul_zero]
  · refine ⟨_, key_ne f (sgl j i (NN - (NN - 1)) ⟨i, j, ga b⟩) (sgl_0 _ _ _ _) ?_⟩
    have h1 : Vn j i (NN - (NN - 1)) (sgl j i (NN - (NN - 1)) ⟨i, j, ga b⟩) _ _ (ga b) = (1 : ℂ) := sgl_eq j i (NN - (NN - 1)) (t₀ := ⟨i, j, ga b⟩) ⟨rfl, rfl, (dga b).trans (by ring)⟩
    have h2 : Vn j i (NN - (NN - 1)) (sgl j i (NN - (NN - 1)) ⟨i, j, ga b⟩) _ _ (gt i) = 0 := sgl_ne _ _ _ (deg_ne (by rw [dga, dgt]; have := hNN; omega))
    rw [h2, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_single j (fun k _ hk => Finset.sum_eq_zero fun a' _ => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single b (fun a' _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h), h1]
    · exact fun h0 => h (by rw [smul_zero, zero_sub, zero_sub, neg_neg] at h0; exact (mul_one _).symm.trans h0)
    · rw [sgl_ne _ _ _ (fun h => ha (ga_inj h)), smul_zero]
    · rw [sgl_ne _ _ _ (fun h => hk (congrArg (fun t : Arr Q => t.2.1) h)), smul_zero]
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dgs, dga]; have := hNN; omega)), smul_zero]
  · refine ⟨augs i NN, fun h0 => h ((augs_apply i NN _).symm.trans h0)⟩

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES SMCD HEART DN

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

section Quiver

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem ind_step (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {P : DQ Q → Prop} (hP : Thick P) (h0 : ∀ i, P (So Q i)) (m : ℕ)
    (ih : ∀ m' < m, ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m' → P (ofM M m1 m2))
    {E : Mdl (gam Q)} (e1 : FinCoh (gam Q) (Hof E)) (e2 : KProj (gam Q) (Hof E)) (hE0 : Module.finrank ℂ (Coh E) = m) {z : E} (hEz : z ∈ E.grading 0) (hEd : E.differential z = 0)
    (hEn : ∀ y, E.differential y ≠ z) (hEt : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) : P (ofM E e1 e2) := by
  classical
  have : Module.Finite ℂ (Coh E) := e1
  obtain ⟨i, ⟨z0, hz0, hdz0, hz0n⟩, hi⟩ := exists_sink hQ (U := {i | ∃ z ∈ E.grading 0, E.differential z = 0 ∧ ∀ y, E.differential y ≠ op (ei i) • z}) (by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hc
    have h2 : ∀ j, ∃ y, E.differential y = op (ei j) • z := fun j => by
      have := hc j
      by_contra h3
      push Not at h3
      exact this ⟨z, hEz, hEd, h3⟩
    choose y hy using h2
    refine hEn (∑ j, y j) ?_
    rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, ← Finset.sum_smul, ← Finset.op_sum, ← sum_ei, op_one, one_smul])
  obtain ⟨g, hg⟩ := map_simple i e2 hEt hz0 hdz0 hz0n (fun k b z hz hdz => by
    by_contra h3
    push Not at h3
    exact hi k b ⟨z, hz, hdz, h3⟩)
  obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g z0) (by rw [differential_closedHom, hdz0, map_zero])
  have hc : c' ≠ 0 := by
    rintro rfl
    exact hg y' (by rw [hy', zero_smul, zero_add])
  obtain ⟨-, hlt⟩ := cone_lt g hdz0 hg (fun s hs => by
    obtain ⟨c, y, hy⟩ := Sm_line i hs
    refine ⟨c / c', y - (c / c') • y', ?_⟩
    rw [hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]; abel)
  exact prop_cone hP g e1 e2 (fin_of_isSm (isSm_Sm i)) (kproj_S i) (h0 i) (ih _ (hE0 ▸ hlt) (cone g) (cone_fin g e1 (fin_of_isSm (isSm_Sm i))) (kproj_cone g e2 (kproj_S i)) rfl)

theorem ind_aux (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {P : DQ Q → Prop} (hP : Thick P) (h0 : ∀ i, P (So Q i)) (m : ℕ) :
    ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m → P (ofM M m1 m2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M m1 m2 hm
    have : Module.Finite ℂ (Coh M) := m1
    by_cases h1 : Module.finrank ℂ (Coh M) = 0
    · exact hP.zero _ (dq_zero (X := ofM M m1 m2) (isZero_of m2 (acyclic_of_finrank h1)))
    obtain ⟨n, ⟨z, hz, hdz, hzn⟩, htop⟩ := exists_top M m1 h1
    refine prop_shift hP m1 m2 n (ind_step hQ hP h0 m ih (E := M.shift n) (z := z) (fin_shift m1 n) (kproj_shift m2 n) ((finrank_shift M n).trans hm) ?_ ?_ ?_ ?_)
    · rw [shift_grading, zero_add]; exact hz
    · exact (shift_differential_apply M n z).trans (by rw [hdz, smul_zero])
    · exact fun y hy => hzn (((n.negOnePow : ℤˣ) : ℤ) • y) ((sgn M n y).symm.trans hy)
    · intro p hp z hz hdz
      rw [shift_grading] at hz
      obtain ⟨y, hy⟩ := htop (p + n) (by omega) z hz (cyc_shift M n z hdz)
      obtain ⟨y', hy'⟩ := bnd_shift M n y
      exact ⟨y', hy'.trans hy⟩

/-- **generation**: a class of objects of `D` that contains the simple objects and is closed under extensions and shifts is all of `D` -/
theorem ind_all (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {P : DQ Q → Prop} (hP : Thick P) (h0 : ∀ i, P (So Q i)) (E : DQ Q) : P E :=
  ind_aux hQ hP h0 _ E.obj.obj E.property.1 E.property.2 rfl

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES SMCD HEART DN

section Cat

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- the pairing `Hom(S, E) × Hom(E, S[N]) → Hom(S, S[N])` is not degenerate, for each `E` -/
def Nd [Dim] (S : C) : Prop := ∀ E : C, (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦NN⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦NN⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

theorem Nd.iso [Dim] {S S' : C} (e : S ≅ S') (h : Nd S) : Nd S' := fun E => by
  have h3 : ∀ {X : C} (x : X ⟶ S⟦NN⟧), x ≫ e.hom⟦NN⟧' = 0 → x = 0 := fun x hx => by
    have := congrArg (· ≫ e.inv⟦NN⟧') hx
    simpa [← Functor.map_comp] using this
  constructor
  · intro f hf
    obtain ⟨g, hg⟩ := (h E).1 (e.hom ≫ f) (fun h0 => hf (by simpa using congrArg (e.inv ≫ ·) h0))
    refine ⟨g ≫ e.hom⟦NN⟧', fun h0 => hg (h3 _ ?_)⟩
    rw [Category.assoc, Category.assoc, h0, comp_zero]
  · intro g hg
    obtain ⟨f, hf⟩ := (h E).2 (g ≫ e.inv⟦NN⟧') (fun h0 => hg (by simpa [← Functor.map_comp] using congrArg (· ≫ e.hom⟦NN⟧') h0))
    refine ⟨e.inv ≫ f, fun h0 => hf ?_⟩
    have h1 : f ≫ g = 0 := by simpa using congrArg (e.hom ≫ ·) h0
    rw [← Category.assoc, h1, zero_comp]

end Cat

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem nh_zero [DecidableEq Q] (i j : Q) {m : ℤ} (h0 : m ≠ 0) (h1 : m ≠ 1) (h2 : m ≠ NN - 1) (h3 : m ≠ NN) : nh i j m = 0 := by
  unfold nh; simp [h0, h1, h2, h3]

theorem nh_symm [DecidableEq Q] (i j : Q) (m : ℤ) : nh i j m = nh j i (NN - m) := by
  unfold nh
  have hN := hNN
  have e1 : (NN - m = 1) ↔ m = NN - 1 := by omega
  have e2 : (NN - m = NN - 1) ↔ m = 1 := by omega
  have e3 : (NN - m = 0 ∨ NN - m = NN) ↔ (m = 0 ∨ m = NN) := by omega
  have e4 : j = i ↔ i = j := eq_comm
  simp only [e1, e2, e3, e4]
  omega

theorem pf_So (i j : Q) : PF (So Q i) (So Q j) := by
  classical
  refine ⟨fin_So i j, Set.Finite.subset (Set.toFinite {0, 1, NN - 1, NN}) ?_⟩
  rintro m ⟨f, hf⟩
  by_contra hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  have h1 := (dim_So i j m).trans (nh_zero i j hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  have := fin_So i j m
  have := Module.finrank_zero_iff.1 h1
  exact hf (Subsingleton.elim _ _)

/-- **K3 (b)**: all Hom spaces of `D` are finite-dimensional, and `Hom(E, F[m]) = 0` for all but finitely many `m` -/
theorem pf_all (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (E F : DQ Q) : PF E F :=
  ind_all hQ (P := fun E => ∀ F, PF E F) thick_L (fun i => ind_all hQ (thick_R (So Q i)) (pf_So i)) E F

theorem nd_So (i j : Q) (n : ℤ) (f : So Q i ⟶ (So Q j)⟦n⟧) (hf : f ≠ 0) : ∃ g : (So Q j)⟦n⟧ ⟶ (So Q i)⟦NN⟧, f ≫ g ≠ 0 := by
  have h0 : dqHom (So Q i) (So Q j) n f ≠ 0 := fun h => hf ((LinearEquiv.map_eq_zero_iff _).1 h)
  obtain ⟨f1, hf1⟩ := rep (M := Sm i) (N := (Sm j).shift n) (dqHom (So Q i) (So Q j) n f)
  obtain ⟨g1, hg1⟩ := nondeg_cl f1 (fun h => h0 (hf1.symm.trans h))
  obtain ⟨g2, hg2⟩ := (comp_bij (P := (Sm j).shift n) (kproj_shift (kproj_S j) n) (aug i) (aug_acyclic i) NN).2 (Hm g1)
  refine nd_lift f g2 fun h1 => hg1 ?_
  have h2 : Hm (f1 ≫ g1) = Hm (0 : Cl (Sm i) (Cj i NN)) := by
    refine ((dgClosedToHomotopy ℂ).map_comp _ _).trans ?_
    refine (congrArg (Hm f1 ≫ ·) hg2.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (Hm (aug i))⟦NN⟧') ((congrArg (· ≫ g2) hf1).trans h1)).trans ?_
    exact zero_comp.trans ((dgClosedToHomotopy ℂ).map_zero _ _).symm
  have h3 := Hm_inj i i NN h2
  have h4 := congrArg (fun f => closedHom f (ve i (gt i))) h3
  simp only [closedHom_comp, closedHom_zero] at h4
  exact h4

/-- the pairing is perfect: `Hom(S_i, E) → Hom(E, S_i[N])^*` is bijective, for all shifts of each `E` -/
theorem pp_So (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) : ∃ tr : (So Q i ⟶ (So Q i)⟦NN⟧) →ₗ[ℂ] ℂ, ∀ E : DQ Q, PP tr E := by
  classical
  have h1 : Module.finrank ℂ (So Q i ⟶ (So Q i)⟦NN⟧) = Module.finrank ℂ ℂ := by
    have hN := hNN
    have a1 : (NN : ℤ) ≠ 1 := by omega
    have a2 : (NN : ℤ) ≠ NN - 1 := by omega
    rw [dim_So, Module.finrank_self]; unfold nh; rw [ite_eq_right a1, ite_eq_right a2]; simp
  have := fin_So i i NN
  let tr : (So Q i ⟶ (So Q i)⟦NN⟧) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ h1
  refine ⟨tr.toLinearMap, fun E => ind_all hQ (thick_P _) (fun j n => ?_) E⟩
  have := fin_So i j n
  have e : (So Q j ⟶ (So Q i)⟦NN - n⟧) ≃ₗ[ℂ] ((So Q j)⟦n⟧ ⟶ (So Q i)⟦NN⟧) := shL _ _ (by ring)
  have := fin_So j i (NN - n)
  have : Module.Finite ℂ ((So Q j)⟦n⟧ ⟶ (So Q i)⟦NN⟧) := Module.Finite.equiv e
  refine ph_base _ (fun f hf => (LinearEquiv.map_eq_zero_iff tr).1 hf) ?_ (nd_So i j n)
  rw [← e.finrank_eq, dim_So, dim_So, nh_symm]

theorem perf_So (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) : Nd (So Q i) := fun E => by
  obtain ⟨tr, h⟩ := pp_So hQ i
  exact PP.nd (h E)

/-- the numerical `N`-duality at `S_i`: `dim Hom(S_i, E[m]) = dim Hom(E, S_i[N - m])` -/
theorem cy_So (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) (E : DQ Q) (m : ℤ) : Module.finrank ℂ (So Q i ⟶ E⟦m⟧) = Module.finrank ℂ (E ⟶ (So Q i)⟦NN - m⟧) := by
  obtain ⟨tr, h⟩ := pp_So hQ i
  have f1 : Module.Finite ℂ (E⟦m⟧ ⟶ (So Q i)⟦NN⟧) := PF.fin (pf_all hQ _ _)
  have e : (E ⟶ (So Q i)⟦NN - m⟧) ≃ₗ[ℂ] (E⟦m⟧ ⟶ (So Q i)⟦NN⟧) := shL _ _ (by ring)
  exact (LinearEquiv.ofBijective _ (h E m)).finrank_eq.trans (Subspace.dual_finrank_eq.trans e.finrank_eq.symm)

end Quiver

end SIMPLESN

end

section

namespace SIMPLESN.K0N

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES SIMPLES DN K0FREE

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Ops

variable (M : Mdl (gam Q))

/-- the sign operator: `x ↦ (-1)^n x` on the piece of degree `n` -/
noncomputable def sg : M →ₗ[ℂ] M :=
  (DirectSum.toModule ℂ ℤ M fun n => ((n.negOnePow : ℤˣ) : ℤ) • (M.grading n).subtype).comp (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

theorem sg_of {n : ℤ} {x : M} (hx : x ∈ M.grading n) : sg M x = ((n.negOnePow : ℤˣ) : ℤ) • x := by
  unfold sg
  rw [LinearMap.comp_apply]
  have h1 : (DirectSum.decomposeLinearEquiv M.grading).toLinearMap x = DirectSum.lof ℂ ℤ (fun n => M.grading n) n ⟨x, hx⟩ := DirectSum.decompose_of_mem _ hx
  rw [h1, DirectSum.toModule_lof]; rfl

/-- two linear maps that agree on the homogeneous elements are equal -/
theorem ext_gr {N : Type} [AddCommGroup N] [Module ℂ N] {F G : M →ₗ[ℂ] N} (h : ∀ n, ∀ x ∈ M.grading n, F x = G x) (x : M) : F x = G x := by
  classical
  rw [← DirectSum.sum_support_decompose M.grading x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => h n _ (SetLike.coe_mem _)

theorem sg_sg (x : M) : sg M (sg M x) = x := by
  refine ext_gr M (F := (sg M).comp (sg M)) (G := LinearMap.id) (fun n x hx => ?_) x
  rw [LinearMap.comp_apply, sg_of M hx, map_zsmul, sg_of M hx, smul_smul, sgn_sq, one_smul]; rfl

theorem sg_d (x : M) : sg M (M.differential x) = -M.differential (sg M x) := by
  refine ext_gr M (F := (sg M).comp M.differential) (G := -(M.differential.comp (sg M))) (fun n x hx => ?_) x
  have h1 : M.differential x ∈ M.grading (n + 1) := M.isCurvedDGRightModule.isHomogeneous.map_mem hx
  rw [LinearMap.comp_apply, sg_of M h1, LinearMap.neg_apply, LinearMap.comp_apply, sg_of M hx, map_zsmul, Int.negOnePow_succ, Units.val_neg, neg_smul]

variable (i : Q)

/-- the action of the idempotent `e_i` -/
noncomputable def ea : M →ₗ[ℂ] M where
  toFun x := op (ei i) • x
  map_add' := smul_add _
  map_smul' c x := smul_comm _ _ _

theorem ea_apply (x : M) : ea M i x = op (ei i) • x := rfl

theorem ea_ea (x : M) : ea M i (ea M i x) = ea M i x := by
  rw [ea_apply, ea_apply, ← mul_smul, ← op_mul, ei_mul]

theorem ea_mem {n : ℤ} {x : M} (hx : x ∈ M.grading n) : ea M i x ∈ M.grading n := act_mem M (zero_add n) (ei_mem i) hx

theorem ea_sg (x : M) : ea M i (sg M x) = sg M (ea M i x) := by
  refine ext_gr M (F := (ea M i).comp (sg M)) (G := (sg M).comp (ea M i)) (fun n x hx => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sg_of M hx, map_zsmul, sg_of M (ea_mem M i hx)]

theorem ea_d (x : M) : ea M i (M.differential x) = M.differential (ea M i x) := (d_op M i x).symm

/-- the projection to the part of the parity `ε = ±1` at the node `i`: `x ↦ (x e_i + ε σ(x e_i)) / 2` -/
noncomputable def pr (ε : ℂ) : M →ₗ[ℂ] M := (1 / 2 : ℂ) • (ea M i + ε • (sg M).comp (ea M i))

theorem pr_apply (ε : ℂ) (x : M) : pr M i ε x = (1 / 2 : ℂ) • (ea M i x + ε • sg M (ea M i x)) := rfl

theorem rl {ε : ℂ} (hε : ε * ε = 1) : Rl M.differential (pr M i ε) (pr M i (-ε)) := by
  have pd (ε : ℂ) (x : M) : pr M i ε (M.differential x) = M.differential (pr M i (-ε) x) := by
    rw [pr_apply, pr_apply, ea_d, sg_d, map_smul, map_add, map_smul, smul_neg, neg_smul]
  refine ⟨sq0 M, fun x => ?_, pd ε, fun x => ?_⟩
  · have h1 : ea M i (pr M i ε x) = pr M i ε x := by
      rw [pr_apply, map_smul, map_add, map_smul, ea_sg, ea_ea]
    have h2 : ε • sg M (pr M i ε x) = pr M i ε x := by
      rw [pr_apply, map_smul, map_add, map_smul, sg_sg, smul_comm ε, smul_add, smul_smul ε ε, hε, one_smul, add_comm]
    rw [pr_apply M i ε (pr M i ε x), h1, h2, ← two_smul ℂ, smul_smul]; norm_num
  · rw [pd (-ε), neg_neg]

end Ops

section Closed

variable {M N : Mdl (gam Q)} (g : Cl M N) (i : Q) (ε : ℂ)

/-- a closed map, as a linear map over `ℂ` -/
noncomputable abbrev gl : M →ₗ[ℂ] N := (closedHom g).restrictScalars ℂ

theorem gl_sg (x : M) : gl g (sg M x) = sg N (gl g x) := by
  refine ext_gr M (F := (gl g).comp (sg M)) (G := (sg N).comp (gl g)) (fun n x hx => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sg_of M hx, map_zsmul, sg_of N (show gl g x ∈ N.grading n from closedHom_mem g hx)]

theorem gl_ea (x : M) : gl g (ea M i x) = ea N i (gl g x) := (closedHom g).map_smul _ _

theorem gl_pr (x : M) : gl g (pr M i ε x) = pr N i ε (gl g x) := by
  rw [pr_apply, pr_apply, map_smul, map_add, map_smul, gl_sg, gl_ea]

theorem gl_d (x : M) : gl g (M.differential x) = N.differential (gl g x) := (differential_closedHom g x).symm

theorem sg_cone (x : M) (y : N) : sg (cone g) ((x, y) : M × N) = ((-sg M x, sg N y) : M × N) := by
  let F : M × N →ₗ[ℂ] M × N := sg (cone g)
  suffices h : F = (-(sg M)).prodMap (sg N) from LinearMap.congr_fun h (x, y)
  refine LinearMap.prod_ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun y => ?_)
  · refine ext_gr M (F := F.comp (LinearMap.inl ℂ M N)) (G := ((-(sg M)).prodMap (sg N)).comp (LinearMap.inl ℂ M N)) (fun n x hx => ?_) x
    have h1 : ((x, 0) : M × N) ∈ (cone g).grading (n - 1) := by
      rw [cone_grading]; exact ⟨by rw [sub_add_cancel]; exact hx, Submodule.zero_mem _⟩
    refine (sg_of (cone g) h1).trans ?_
    show (((n - 1).negOnePow : ℤˣ) : ℤ) • ((x, 0) : M × N) = (-sg M x, sg N 0)
    rw [sg_of M hx, map_zero, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul, Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero]
  · refine ext_gr N (F := F.comp (LinearMap.inr ℂ M N)) (G := ((-(sg M)).prodMap (sg N)).comp (LinearMap.inr ℂ M N)) (fun n y hy => ?_) y
    have h1 : ((0, y) : M × N) ∈ (cone g).grading n := by
      rw [cone_grading]; exact ⟨Submodule.zero_mem _, hy⟩
    refine (sg_of (cone g) h1).trans ?_
    show ((n.negOnePow : ℤˣ) : ℤ) • ((0, y) : M × N) = (-sg M 0, sg N y)
    rw [sg_of N hy, map_zero, neg_zero, Prod.smul_mk, smul_zero]

theorem pr_cone (x : M) (y : N) : pr (cone g) i ε ((x, y) : M × N) = ((pr M i (-ε) x, pr N i ε y) : M × N) := by
  have h1 : ea (cone g) i ((x, y) : M × N) = ((ea M i x, ea N i y) : M × N) := rfl
  rw [pr_apply, h1, sg_cone, pr_apply, pr_apply]
  refine Prod.ext ?_ ?_
  · show (1 / 2 : ℂ) • (ea M i x + ε • -sg M (ea M i x)) = _
    rw [smul_neg, neg_smul]
  · rfl

end Closed

/-- the dimension of the part of the cohomology of the parity `ε` at the node `i` -/
noncomputable def hd (M : Mdl (gam Q)) (i : Q) (ε : ℂ) : ℕ := Module.finrank ℂ (Hq M.differential (pr M i ε))

/-- **the Euler characteristic at the node `i`**: `dim H^even(M) e_i - dim H^odd(M) e_i` -/
noncomputable def chi (i : Q) (M : Mdl (gam Q)) : ℤ := (hd M i 1 : ℤ) - hd M i (-1)

theorem finHq {M : Mdl (gam Q)} (hM : FinCoh (gam Q) (Hof M)) (p : M →ₗ[ℂ] M) : Module.Finite ℂ (Hq M.differential p) :=
  have : Module.Finite ℂ (LinearMap.ker M.differential ⧸ (LinearMap.range M.differential).comap (LinearMap.ker M.differential).subtype) := hM
  fin_Hq p

theorem chi_cone (i : Q) {M N : Mdl (gam Q)} (g : Cl M N) (hM : FinCoh (gam Q) (Hof M)) (hN : FinCoh (gam Q) (Hof N)) : chi i N = chi i M + chi i (cone g) := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℕ, ∀ ε, r ε = Module.finrank ℂ (LinearMap.range (cmap (gl g) (gl_d g) (gl_pr g i ε))) := ⟨_, fun _ => rfl⟩
  have key (ε : ℂ) (hε : ε * ε = 1) : hd (cone g) i ε + r ε + r (-ε) = hd N i ε + hd M i (-ε) := by
    have := finHq hM (pr M i (-ε))
    have := finHq hN (pr N i ε)
    have := finHq (cone_fin g hM hN) (pr (cone g) i ε)
    rw [hr, hr]
    exact cone_count (rl M i hε) (rl N i hε) (gl g) (gl_d g) (gl_pr g i ε) (gl_pr g i (-ε)) (D := (cone g).differential) (P := pr (cone g) i ε)
      (fun x y => cone_differential_apply g (x, y)) (pr_cone g i ε)
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [neg_neg] at k2
  unfold chi
  omega

/-- the dimensions of the parts of the cohomology do not grow along an isomorphism of the homotopy category -/
theorem hd_le {M N : Mdl (gam Q)} (hN : FinCoh (gam Q) (Hof N)) (e : Hof M ≅ Hof N) (i : Q) (ε : ℂ) : hd M i ε ≤ hd N i ε := by
  obtain ⟨a, ha⟩ := rep e.hom
  obtain ⟨b, hb⟩ := rep e.inv
  have h1 : Hm (a ≫ b) = Hm (𝟙 _) := by
    refine ((dgClosedToHomotopy ℂ).map_comp _ _).trans ?_
    rw [ha, hb, e.hom_inv_id]; exact ((dgClosedToHomotopy ℂ).map_id _).symm
  have := finHq hN (pr N i ε)
  refine LinearMap.finrank_le_finrank_of_injective (f := cmap (gl a) (gl_d a) (gl_pr a i ε)) ((injective_iff_map_eq_zero _).2 fun c hc' => ?_)
  obtain ⟨x, hx, rfl⟩ := hc_ind c
  obtain ⟨w, hw⟩ := (hc_zero _).1 (show hc (gl a x) _ = 0 from hc')
  obtain ⟨y, hy⟩ := hm_eq h1 hx.1
  rw [closedHom_comp, closedHom_id, LinearMap.comp_apply, LinearMap.id_apply] at hy
  refine (hc_zero hx).2 ⟨closedHom b w - y, ?_⟩
  rw [map_sub, differential_closedHom, hw, sub_eq_iff_eq_add]; exact hy

theorem chi_iso {M N : Mdl (gam Q)} (hM : FinCoh (gam Q) (Hof M)) (hN : FinCoh (gam Q) (Hof N)) (e : Hof M ≅ Hof N) (i : Q) : chi i M = chi i N := by
  unfold chi
  rw [le_antisymm (hd_le hN e i 1) (hd_le hM e.symm i 1), le_antisymm (hd_le hN e i (-1)) (hd_le hM e.symm i (-1))]

theorem chi_simple [DecidableEq Q] {i j : Q} {M : Mdl (gam Q)} (hM : IsSm j M) : chi i M = if i = j then 1 else 0 := by
  have fi := fun p => finHq (fin_of_isSm hM) p
  obtain ⟨x, hx0, hx, hxn, hl, y0, hy0⟩ := hM
  have hs : sg M x = x := by rw [sg_of M hx0, Int.negOnePow_zero]; exact one_smul _ _
  have hse : sg M (ea M i x) = ea M i x := by rw [← ea_sg, hs]
  have hm : pr M i (-1) x = 0 := by rw [pr_apply, hse, neg_smul, one_smul, add_neg_cancel, smul_zero]
  have hp : pr M i 1 x = ea M i x := by
    rw [pr_apply, hse, one_smul, ← two_smul ℂ, smul_smul]; norm_num
  have h1 : hd M i (-1) = 0 := by
    have := fi (pr M i (-1))
    refine Module.finrank_zero_iff.2 ⟨fun a b => ?_⟩
    have key : ∀ a : Hq M.differential (pr M i (-1)), a = 0 := fun a => by
      obtain ⟨z, hz, rfl⟩ := hc_ind a
      obtain ⟨c, y, hy⟩ := hl z hz.1
      refine (hc_zero hz).2 ⟨pr M i 1 y, ?_⟩
      have h2 := (rl M i (ε := 1) (by norm_num)).qd y
      rw [← h2, ← hz.2, hy, map_add, map_smul, hm, smul_zero, zero_add]
    rw [key a, key b]
  have hl' : ∀ z ∈ Zs M.differential (pr M i 1), ∃ (c : ℂ) (y : M), z = c • ea M i x + M.differential y := fun z hz => by
    obtain ⟨c, y, hy⟩ := hl z hz.1
    refine ⟨c, pr M i (-1) y, ?_⟩
    have h2 := (rl M i (ε := 1) (by norm_num)).pd y
    rw [← h2, ← hp, ← map_smul, ← map_add, ← hy, hz.2]
  unfold chi
  rw [h1]
  split_ifs with hij
  · subst hij
    have hz : ea M i x ∈ Zs M.differential (pr M i 1) := by
      refine ⟨by rw [← ea_d, hx, map_zero], ?_⟩
      rw [← hp]; exact (rl M i (ε := 1) (by norm_num)).pp x
    have h2 : hd M i 1 = 1 := by
      refine finrank_eq_one (hc _ hz) (fun h => ?_) fun a => ?_
      · obtain ⟨y, hy⟩ := (hc_zero hz).1 h
        exact hxn (y - y0) (by rw [map_sub, hy]; exact sub_eq_of_eq_add hy0)
      · obtain ⟨z, hz', rfl⟩ := hc_ind a
        obtain ⟨c, y, hy⟩ := hl' z hz'
        exact ⟨c, (hc_eq (Submodule.smul_mem _ c hz) hz').2 ⟨-y, by rw [hy, map_neg]; abel⟩⟩
    rw [h2]; rfl
  · have h3 : ∃ w, M.differential w = ea M i x := by
      refine ⟨-(op (ei i) • y0), ?_⟩
      have h4 : op (ei i) • op (ei j) • x = 0 := by rw [← mul_smul, ← op_mul, ei_ne (Ne.symm hij)]; exact op0 M x
      rw [hy0, smul_add] at h4
      rw [map_neg, d_op]; exact (eq_neg_of_add_eq_zero_left h4).symm
    obtain ⟨w, hw⟩ := h3
    have h2 : hd M i 1 = 0 := by
      have := fi (pr M i 1)
      refine Module.finrank_zero_iff.2 ⟨fun a b => ?_⟩
      have key : ∀ a : Hq M.differential (pr M i 1), a = 0 := fun a => by
        obtain ⟨z, hz, rfl⟩ := hc_ind a
        obtain ⟨c, y, hy⟩ := hl' z hz
        exact (hc_zero hz).2 ⟨c • w + y, by rw [map_add, map_smul, hw, hy]⟩
      rw [key a, key b]
    rw [h2]; rfl

end Quiver

end SIMPLESN.K0N

end

section

namespace SIMPLESN.K0N

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG SIMPLES SIMPLES DN K0FREE

section Quiver

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the Euler characteristic at the node `i` on `D` -/
noncomputable def chiD (i : Q) (E : DQ Q) : ℤ := chi i E.obj.obj

theorem chiD_add (i : Q) : IsAddG (chiD (Q := Q) i) :=
  isAddG_D (h := gam Q) (chi i) (fun M N hM hN e => chi_iso hM hN e i) fun M N g hM hN => chi_cone i g hM hN

theorem chiD_simple [DecidableEq Q] {i j : Q} {S : DQ Q} (hS : IsSimpleAt j S) : chiD i S = if i = j then 1 else 0 := chi_simple hS

theorem basis_D (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (S : Q → DQ Q) (hS : IsSimples S) : IsK0Basis S := by
  classical
  exact basis (S := S) (χ := chiD) chiD_add (fun i j => chiD_simple (hS j)) (fun G _ f hf h0 => k0gen hQ S hS G f hf h0) (fun f hf h0 => k0gen hQ S hS ℂ f hf h0)

end Quiver

end SIMPLESN.K0N

end

section

namespace HEARTN

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG SMCD DN

/-- the Euler form at an object `S` with the numerical `N`-duality: `χ(S,F) = (-1)^N χ(F,S)` -/
theorem chi_dual {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] {N : ℤ} {S : C}
    (h : ∀ (F : C) (m : ℤ), Module.finrank ℂ (S ⟶ F⟦m⟧) = Module.finrank ℂ (F ⟶ S⟦N - m⟧)) (F : C) : DICT.chi S F = (N.negOnePow : ℤ) * DICT.chi F S := by
  unfold DICT.chi
  rw [← smul_eq_mul, smul_finsum, ← finsum_comp_equiv (Equiv.subLeft N) (f := fun m : ℤ => (N.negOnePow : ℤ) • ((m.negOnePow : ℤ) * (Module.finrank ℂ (F ⟶ S⟦m⟧) : ℤ)))]
  refine finsum_congr fun m => ?_
  show _ = (N.negOnePow : ℤ) * ((((N - m).negOnePow : ℤˣ) : ℤ) * (Module.finrank ℂ (F ⟶ S⟦N - m⟧) : ℤ))
  rw [h F m, Int.negOnePow_sub, Units.val_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- the two texts of "additive on the triangles" are the same -/
theorem addv_iff {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [AddCommGroup G] {f : C → G} :
    Addv f ↔ SIMPLES.IsAddG f := Iff.rfl

section Main

variable [SIMPLESN.Dim] {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

local notation "NN" => (SIMPLESN.NN : ℤ)

theorem ex : EX NN B := fun i => ⟨SIMPLESN.So B i, SIMPLESN.isSimpleAt_So i⟩

theorem uniq : UNIQ NN B := fun i hi S S' h h' => SIMPLESN.simple_unique (i := i) hi h h'

theorem char [DecidableEq B] : CHAR NN B := ⟨SIMPLESN.K0N.chiD, fun i => addv_iff.2 (SIMPLESN.K0N.chiD_add i), fun i j S hS => SIMPLESN.K0N.chiD_simple (i := i) hS⟩

theorem uniq' (hQ : NoCirc B) {i : B} {S S' : DQN B NN} (h : IsSimpleAtN NN i S) (h' : IsSimpleAtN NN i S') : Nonempty (S ≅ S') :=
  uniq i ⟨fun b => absurd (hQ i b.toPath) (by simp)⟩ S S' h h'

theorem kfree (hQ : NoCirc B) : KFREE NN B := fun S hS => SIMPLESN.K0N.basis_D hQ S hS

theorem k2 (hQ : NoCirc B) : K2 NN B := by
  refine ⟨⟨SIMPLESN.So B, SIMPLESN.isSimpleAt_So⟩, fun S hS => ⟨fun S' hS' i => uniq' hQ (hS i) (hS' i), HEART.k0_same (kfree hQ S hS).1, fun E => ?_⟩⟩
  exact SIMPLESN.ind_all hQ (HEART.thick_up S) (fun i => (HEART.thick_up S).iso (uniq' hQ (hS i) (SIMPLESN.isSimpleAt_So i)).some (HEART.up_self S i)) E

theorem k3b [DecidableEq B] (hQ : NoCirc B) : K3b NN B := by
  have hN : 3 ≤ NN := SIMPLESN.hNN
  refine ⟨fun E F => HEART.PF.fin (SIMPLESN.pf_all hQ E F), fun E F => (SIMPLESN.pf_all hQ E F).2, fun S hS i j m => ?_⟩
  obtain ⟨e⟩ := uniq' hQ (hS i) (SIMPLESN.isSimpleAt_So i)
  obtain ⟨e'⟩ := uniq' hQ (hS j) (SIMPLESN.isSimpleAt_So j)
  refine (HEART.fr_iso e e' m).trans ((SIMPLESN.dim_So i j m).trans ?_)
  unfold SIMPLESN.nh
  by_cases h0 : m = 0
  · subst h0; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  by_cases h1 : m = 1
  · subst h1; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right one_ne_zero, ite_eq_left rfl, add_zero, add_zero]
  by_cases h2 : m = NN - 1
  · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl, zero_add, add_zero]
  by_cases h3 : m = NN
  · subst h3; simp [h0, h1, h2]
  simp [h0, h1, h2, h3]

theorem k4 (hQ : NoCirc B) : K4 NN B := fun i S hS => (SIMPLESN.perf_So hQ i).iso (uniq' hQ hS (SIMPLESN.isSimpleAt_So i)).some.symm

theorem hz [DecidableEq B] (hQ : NoCirc B) {E F : DQN B NN} (h : Module.finrank ℂ (E ⟶ F) = 0) (f : E ⟶ F) : f = 0 := by
  have := (k3b hQ).1 E F
  have := Module.finrank_zero_iff.1 h
  exact Subsingleton.elim _ _

theorem smcs [DecidableEq B] (hQ : NoCirc B) : SMCS NN B := fun S hS => by
  have hN : 3 ≤ NN := SIMPLESN.hNN
  obtain ⟨h1, -, h3⟩ := k3b hQ
  have h0 : ∀ E F : DQN B NN, Module.finrank ℂ (E ⟶ F⟦(0 : ℤ)⟧) = Module.finrank ℂ (E ⟶ F) := fun E F => (Linear.homCongr ℂ (Iso.refl E) ((shiftFunctorZero (DQN B NN) ℤ).app F)).finrank_eq
  refine ⟨fun i j m hm f => hz hQ ?_ f, fun i j hij f => hz hQ ?_ f, fun i => ?_, ((k2 hQ).2 S hS).2.2⟩
  · rw [h3 S hS, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [← h0, h3 S hS, ite_eq_left rfl, ite_eq_right hij]
  · rw [← h0, h3 S hS, ite_eq_left rfl, ite_eq_left rfl]

/-- the numerical `N`-duality at a simple object: `dim Hom(S, F[m]) = dim Hom(F, S[N - m])` for all `F`, `m` -/
theorem cy (hQ : NoCirc B) {i : B} {S : DQN B NN} (hS : IsSimpleAtN NN i S) (F : DQN B NN) (m : ℤ) : Module.finrank ℂ (S ⟶ F⟦m⟧) = Module.finrank ℂ (F ⟶ S⟦NN - m⟧) := by
  obtain ⟨e⟩ := uniq' hQ hS (SIMPLESN.isSimpleAt_So i)
  exact (HEART.fr_iso e (Iso.refl F) m).trans ((SIMPLESN.cy_So hQ i F m).trans (HEART.fr_iso (Iso.refl F) e.symm (NN - m)))

/-- an additive function to `ℤ` that is 0 at the simple objects is 0 -/
theorem van (hQ : NoCirc B) {S : B → DQN B NN} (hS : Simples NN B S) {f : DQN B NN → ℤ} (hf : Addv f) (h0 : ∀ i, f (S i) = 0) (E : DQN B NN) : f E = 0 :=
  SIMPLESN.k0gen hQ S hS ℤ f (addv_iff.1 hf) h0 E

/-- the Euler form is additive in the second variable -/
theorem add2 [DecidableEq B] (hQ : NoCirc B) (E : DQN B NN) : Addv (DICT.chi E) :=
  DICT.chi_addv (k3b hQ).1 (fun X Y => ((k3b hQ).2.1 X Y).subset fun m hm => by
    by_contra h
    refine hm (DICT.fr_zero fun f => ?_)
    by_contra h'; exact h ⟨f, h'⟩) E

theorem sq1 (N : ℤ) : (N.negOnePow : ℤ) * (N.negOnePow : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- the Euler form at a simple object: `χ(F,S) = (-1)^N χ(S,F)` -/
theorem dual1 (hQ : NoCirc B) {i : B} {S : DQN B NN} (hS : IsSimpleAtN NN i S) (F : DQN B NN) : DICT.chi F S = (Int.negOnePow NN : ℤ) * DICT.chi S F := by
  rw [chi_dual (cy hQ hS) F, ← mul_assoc, sq1, one_mul]

/-- the Euler form is additive in the first variable -/
theorem add1 [DecidableEq B] (hQ : NoCirc B) (F : DQN B NN) : Addv fun E : DQN B NN => DICT.chi E F := fun T hT => by
  obtain ⟨S, hS⟩ := (k2 hQ).1
  have h : ∀ G, DICT.chi T.obj₂ G - (DICT.chi T.obj₁ G + DICT.chi T.obj₃ G) = 0 := by
    refine van hQ hS (f := fun G => DICT.chi T.obj₂ G - (DICT.chi T.obj₁ G + DICT.chi T.obj₃ G)) (fun U hU => ?_) fun i => ?_
    · show DICT.chi _ U.obj₂ - (DICT.chi _ U.obj₂ + DICT.chi _ U.obj₂) = _ - (_ + _) + (_ - (_ + _))
      rw [add2 hQ _ U hU, add2 hQ _ U hU, add2 hQ _ U hU]; ring
    · show DICT.chi _ (S i) - (DICT.chi _ (S i) + DICT.chi _ (S i)) = 0
      rw [dual1 hQ (hS i), dual1 hQ (hS i), dual1 hQ (hS i), add2 hQ (S i) T hT]; ring
  exact sub_eq_zero.1 (h F)

/-- `χ(E,F) = (-1)^N χ(F,E)` -/
theorem symm [DecidableEq B] (hQ : NoCirc B) (E F : DQN B NN) : DICT.chi E F = (Int.negOnePow NN : ℤ) * DICT.chi F E := by
  obtain ⟨S, hS⟩ := (k2 hQ).1
  refine sub_eq_zero.1 (van hQ hS (f := fun E => DICT.chi E F - (Int.negOnePow NN : ℤ) * DICT.chi F E) (fun T hT => ?_) (fun i => ?_) E)
  · have h1 : DICT.chi T.obj₂ F = DICT.chi T.obj₁ F + DICT.chi T.obj₃ F := add1 hQ F T hT
    show DICT.chi T.obj₂ F - _ * DICT.chi F T.obj₂ = DICT.chi T.obj₁ F - _ * DICT.chi F T.obj₁ + (DICT.chi T.obj₃ F - _ * DICT.chi F T.obj₃)
    rw [h1, add2 hQ F T hT]; ring
  · show DICT.chi (S i) F - _ * DICT.chi F (S i) = 0
    rw [dual1 hQ (hS i), ← mul_assoc, sq1, one_mul, sub_self]

/-- the values of the Euler form on the simple objects -/
theorem val [DecidableEq B] (hQ : NoCirc B) {S : B → DQN B NN} (hS : Simples NN B S) (i j : B) :
    DICT.chi (S i) (S j) = (if i = j then 1 + (Int.negOnePow NN : ℤ) else 0) - (Fintype.card (j ⟶ i) : ℤ) - (Int.negOnePow NN : ℤ) * (Fintype.card (i ⟶ j) : ℤ) := by
  have hN : 3 ≤ NN := SIMPLESN.hNN
  have h3 := (k3b hQ).2.2 S hS i j
  have hs : (Function.support fun m : ℤ => (m.negOnePow : ℤ) * (Module.finrank ℂ (S i ⟶ (S j)⟦m⟧) : ℤ)) ⊆ (({0, 1, NN - 1, NN} : Finset ℤ) : Set ℤ) := by
    intro m hm
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    refine hm ?_
    show (m.negOnePow : ℤ) * (Module.finrank ℂ (S i ⟶ (S j)⟦m⟧) : ℤ) = 0
    rw [h3 m, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2, Nat.cast_zero, mul_zero]
  unfold DICT.chi
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [h3 0, h3 1, h3 (NN - 1), h3 NN, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left rfl, ite_eq_right (by omega : ¬ NN - 1 = 0), ite_eq_right (by omega : ¬ NN - 1 = 1), ite_eq_left rfl,
    ite_eq_right (by omega : ¬ NN = 0), ite_eq_right (by omega : ¬ NN = 1), ite_eq_right (by omega : ¬ NN = NN - 1), ite_eq_left rfl, Int.negOnePow_sub, Int.negOnePow_zero, Int.negOnePow_one]
  by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]; ring

theorem eul [DecidableEq B] (hQ : NoCirc B) : EUL NN B := ⟨fun _ hS i j => val hQ hS i j, add2 hQ, add1 hQ, symm hQ⟩

end Main

theorem dyn_circ {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hB : Dyn B) : NoCirc B := fun i p => by
  obtain ⟨M, W, _, _, cs, -, -, hO⟩ := hB
  exact SIMPLES.orient_no_circle cs hO i p

theorem unit_dim [SIMPLESN.Dim] (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] :
    EX SIMPLESN.NN B ∧ UNIQ SIMPLESN.NN B ∧ CHAR SIMPLESN.NN B ∧ (NoCirc B → K2 SIMPLESN.NN B ∧ KFREE SIMPLESN.NN B ∧ K3b SIMPLESN.NN B ∧ K4 SIMPLESN.NN B ∧ SMCS SIMPLESN.NN B ∧ EUL SIMPLESN.NN B) ∧ (Dyn B → NoCirc B) :=
  ⟨ex, uniq, char, fun hQ => ⟨k2 hQ, kfree hQ, k3b hQ, k4 hQ, smcs hQ, eul hQ⟩, dyn_circ⟩

theorem unitProof_HEARTN : UNIT_HEARTN := fun N hN B _ _ _ _ => @unit_dim ⟨N, hN⟩ B _ _ _ _

end HEARTN

end
