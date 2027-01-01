/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations) from the Tau Ceti project, or follow its proofs:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Library.MilnorBase.RootSystem.Basic

@[expose] public section

namespace F19

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the
index set: the symmetric form whose Gram matrix in the basis of simple roots has entries
`-cos (π / M i i')`. The diagonal entries are `-cos π = 1`, and a pair of indices with no
relation between them (`M i i' = 0`, read as `∞`) contributes `-cos 0 = -1`. -/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦
    Finsupp.linearCombination ℝ fun i' ↦ -cos (π / M i i')

/-- **The simple reflection of the geometric representation** attached to an index `i`: the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the
hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`. -/
noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

/-- **The simple reflections of the geometric representation satisfy the Coxeter relations.** -/
theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F8.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The standard geometric representation of a Coxeter system**: the representation of `W` on
the free real vector space on the index set in which the `i`-th simple reflection acts as the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for
the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
The Coxeter relations hold, but for three different reasons. At `i = i'` the entry is `1` and the
relation says that a reflection is an involution. For `i ≠ i'` with `M i i'` nonzero, hence at least
two (an off-diagonal entry is never `1`), the plane spanned by the two simple roots is Euclidean and
the two reflections compose to the rotation through `2 π / M i i'`, whose `M i i'`-th power is the
identity. For `i ≠ i'` with
`M i i' = 0`, read as `∞`, that plane is instead degenerate and the composite is a shear, of
infinite order; there the relation to be checked is the vacuous `(σᵢ σᵢ')^0 = 1`. -/
noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

/-- The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`. -/
def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

/-- `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`. -/
def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

/-- The positive roots `Φ⁺`: the roots with all coefficients `≥ 0`. -/
def positiveRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonneg β}

end Roots

section Graphs

/-- The Coxeter graph of `M`: vertices `B`, `i ~ j` iff `i ≠ j` and `M i j ≠ 2` (an entry `0`, read as
`∞`, is an edge). -/
def coxeterGraph {B : Type*} (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end Graphs

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def tElt [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) : W :=
  cs.wordProd (Finset.univ.filter (fun i => c i = e)).toList

noncomputable def aprRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  positiveRoots cs ∪ Set.range (fun i => -simpleRoot i)

open Classical in
noncomputable def tau [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) (α : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, c i ≠ e ∧ α = -simpleRoot i then α
  else CoxeterSystem.geometricRepresentation cs (tElt cs c e) α

noncomputable def epsForm [Fintype B] (c : B → Bool) (u v : B →₀ ℝ) : ℝ :=
  ∑ i, (if c i then (1 : ℝ) else -1) * u i * v i

noncomputable def fzD [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (α β : B →₀ ℝ) : ℝ :=
  max (max (epsForm c α (tau cs c true β)) (epsForm c (tau cs c true α) β)) 0

end NewDefs

end F19
