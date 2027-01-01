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
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Data.Fin.Tuple.Basic
public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

namespace F22

attribute [local instance high] Finset.decidableDforallFinset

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
  exact F16.CoxeterMatrix.isLiftable_geometricReflection M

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

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

/-- A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of
pairwise commuting simple reflections. The colouring is data: no node colour is fixed. -/
structure Bicolouring (cs : CoxeterSystem M W) where
  /-- The colour of each index. -/
  colour : B → Bool
  /-- Simple reflections of the same colour commute. -/
  comm : ∀ i j, colour i = colour j → Commute (cs.simple i) (cs.simple j)

/-- The product of the simple reflections of colour `b` (in any order: they commute): `c_b = χ.prod true`,
`c_w = χ.prod false`. -/
noncomputable def Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

/-- `h = orderOf (c_b * c_w)`, the order of the bipartite product. -/
noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

/-- `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`. -/
def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

def IsRootReflection (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) : Prop :=
  ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β ∧
    t = w * cs.simple i * w⁻¹

end Roots

structure CPFVtx (B : Type) where
  /-- The root `a = p(a, y)` of the vertex. -/
  root : B →₀ ℝ
  /-- The point `y` of the vertex (`y ∈ W x_a` for a vertex of `CPF(W)`). -/
  pt : B →₀ ℝ

@[instance_reducible]
noncomputable def CPFVtx.linearOrder (B : Type) : LinearOrder (CPFVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] CPFVtx.linearOrder

structure AtomOf (V : Type*) where
  /-- The vertices of `Y` that the atom consists of. -/
  val : Finset V

/-- A linear order on `AtomOf V` (any linear order would do, as for `CPFVtx.linearOrder`); a `def` made a
LOCAL instance (instance-reducible). -/
@[instance_reducible]
noncomputable def AtomOf.linearOrder (V : Type*) : LinearOrder (AtomOf V) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] AtomOf.linearOrder

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) :=
  letI : Fintype W := Fintype.ofFinite W
  ((Finset.univ : Finset (W × B)).image
      (fun p => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))).filter IsNonneg ∪
    (Finset.univ : Finset B).image (fun i => -simpleRoot i)

open Classical in
noncomputable def Rphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, χ.colour i = false ∧ a = simpleRoot i then -a
  else if ∃ i, χ.colour i = true ∧ a = -simpleRoot i then -a
  else CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a

open Classical in
noncomputable def Sphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then a
  else if ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i) then -a
  else CoxeterSystem.geometricRepresentation cs (χ.prod true) a

def Compat [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : Prop :=
  ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i ∧ ((Rphi χ)^[k] b) i = 0

open Classical in
noncomputable def gammaC [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Finset (Finset (B →₀ ℝ)) :=
  (aPos cs).powerset.filter (fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b)

noncomputable def lev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : ℕ) : Set (B →₀ ℝ) :=
  if i % 2 = 0 then (Rphi χ)^[i / 2] '' {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j}
  else (Rphi χ)^[i / 2] '' {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j}

noncomputable def xv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  Classical.epsilon fun x : B →₀ ℝ =>
    x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a

open Classical in
noncomputable def cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Finset (Finset (CPFVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((gammaC χ) ×ˢ (Finset.univ : Finset W)).image fun p =>
    p.1.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs p.2 (xv χ a)⟩ : CPFVtx B)

noncomputable def rootRefl (cs : CoxeterSystem M W) (β : B →₀ ℝ) : W :=
  Classical.epsilon (IsRootReflection cs β)

open Classical in
noncomputable def lvlFactor [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) (i : ℕ) :
    W :=
  if a ∈ lev χ i then rootRefl cs a else 1

noncomputable def kappa [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : W :=
  ((List.range χ.order).map (lvlFactor χ a)).prod

noncomputable def lam [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : W :=
  lvlFactor χ a 0 * χ.prod false

/-- **D8, the chosen `u`.** For a vertex `(a, y)` with `y ∈ W x_a`: some `u` with `σ(u) x_a = y`
(`Classical.epsilon`; any value when there is none). -/
noncomputable def chooseU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a y : B →₀ ℝ) : W :=
  Classical.epsilon fun u : W => CoxeterSystem.geometricRepresentation cs u (xv χ a) = y

noncomputable def Rx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B :=
  ⟨Rphi χ v.root, CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt * kappa χ v.root)
    (xv χ (Rphi χ v.root))⟩

/-- **D8, JV's `S` on `X`, at vertex level.** JV Def. 6.1: `S(f, wW_f) = (Sf, wW_f λ_f)`; on the vertex
`(a, σ(u) x_a)`: `(S a, σ(u λ_{a}) x_{S a})`. -/
noncomputable def Sx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B :=
  ⟨Sphi χ v.root, CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt * lam χ v.root)
    (xv χ (Sphi χ v.root))⟩

/-- **D8, `SR = S ∘ R`** (`R` first; JV (32): `SR(f, wW_f) = (SRf, wW_f μ_f)`, `μ_f = κ_f λ_{Rf}`). -/
noncomputable def SRx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B :=
  Sx χ (Rx χ v)

noncomputable def act (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) : CPFVtx B :=
  ⟨v.root, CoxeterSystem.geometricRepresentation cs u v.pt⟩

end CPF

inductive Refl
  | S
  | SR

section CPF2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- **D9, `F` on `X`.** `S ↦ Sx`, `SR ↦ SRx`. -/
noncomputable def Fx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Refl → CPFVtx B → CPFVtx B
  | Refl.S => Sx χ
  | Refl.SR => SRx χ

end CPF2

end F22
