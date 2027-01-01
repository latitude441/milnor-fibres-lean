/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Cluster parking complexes and Milnor fibres of reflection groups: the two main theorems

Paper: W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*. This file states its Theorems 1.1 and 1.2 with Mathlib as the only import;
`Solution.lean` proves them.

**The question.** Douvropoulos and Josuat-Vergès (arXiv:2402.03052) attached to a finite irreducible real reflection group `W` and a level `m ≥ 1` a simplicial complex
`CPF^(m)(W)` of cluster parking functions, and asked for a cyclic symmetry of order `D = mh + 2` that is compatible with `W`, where `h` is the Coxeter number.
Josuat-Vergès (arXiv:2607.04999) constructed one. The theorems give a model of the complex on which both symmetries are linear: the Milnor fibre `{Q = 1}` of a
`W`-invariant form `Q` of degree `D` with an isolated critical point, where `e^(2πi/D)` acts by multiplication.
**Scope.** Theorem 1.1 is for the levels `m ≥ 2`. For `m = 1` its second part is open for the types `E_6`, `E_7`, `E_8`, `F_4` and `H_4`, and this file makes no claim for
`m = 1`. Theorem 1.2 is for even `m`.

Conventions.
* `W` is given by a Coxeter system `(W, (s_i))` with `W` finite and a connected diagram, acting on `V = ℝ^ι` by its reflections. The coordinates of a vector are its
  coefficients in the basis of the simple roots `α_i`, and `⟨α_i, α_j⟩ = -2 cos (π / M i j)`, so `⟨α_i, α_i⟩ = 2`.
* `V_ℂ = ℂ^ι` in the same basis. So `V` is the set of the points with real coordinates, and complex conjugation acts on each coordinate.
* A group that acts on two spaces is given by a list of its elements (repetitions are allowed) with the two maps of each element: `(w, k)` for `(w, e^(2πik/D))` in `W ×
  μ_D`, and `(w, k, s)` for the product of `s` (complex conjugation or the identity) and `(w, e^(2πik/D))` in `W × Dih`, where `Dih` is the dihedral group of order `2D`.
-/

noncomputable section

namespace MilnorFibres.Challenge
open MvPolynomial

/-! ## The reflection group -/
section group

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] {M : CoxeterMatrix ι}

/-- The inner products `⟨α_i, α_j⟩ = -2 cos (π / M i j)` of the simple roots. -/
def gram (M : CoxeterMatrix ι) : Matrix ι ι ℝ := Matrix.of fun i j => -2 * Real.cos (Real.pi / M i j)
/-- The inner product of `V`. -/
def ip (M : CoxeterMatrix ι) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * gram M i j * y j
/-- The simple root `α_i`. -/
def simpleRoot (i : ι) : ι → ℝ := Pi.single i 1

/-- The vector `ω_i` of the dual basis: `⟨ω_i, α_j⟩` is `1` for `i = j` and `0` otherwise. Its coefficients are the row `i` of the inverse of the matrix `gram`, which is
positive definite for finite `W`. -/
def weight (M : CoxeterMatrix ι) (i : ι) : ι → ℝ := fun j => (gram M)⁻¹ i j
/-- The Coxeter diagram: `i` and `j` are joined if `i ≠ j` and `s_i`, `s_j` do not commute. -/
def diagram (M : CoxeterMatrix ι) : SimpleGraph ι := SimpleGraph.fromRel fun i j => M i j ≠ 2

/-- The data of the theorems: the irreducible reflection group `W` with its action on `V`, and a two-colouring of its diagram. For a finite `W` with a connected diagram
such data exist (`setting_exists` below): `ρ` is the geometric representation, which `reflection` determines because the `s_i` generate `W`. -/
structure Setting (cs : CoxeterSystem M W) where
  /-- The action of `W` on `V`, as matrices in the basis of the simple roots. -/
  ρ : W →* Matrix ι ι ℝ
  /-- The simple reflections: `s_i x = x - ⟨α_i, x⟩ α_i`. -/
  reflection : ∀ i x, (ρ (cs.simple i)).mulVec x = x - ip M (simpleRoot i) x • simpleRoot i
  /-- `W` is irreducible (and of rank at least one). -/
  connected : (diagram M).Connected
  /-- The colouring `I = I_0 ⊔ I_1`. -/
  colour : ι → ZMod 2
  /-- Joined nodes have different colours. -/
  proper : ∀ i j, (diagram M).Adj i j → colour i ≠ colour j

/-- The longest element `w_0`: an element of the greatest length. A finite `W` has exactly one, and the choice operator `epsilon` returns it. -/
def longest (cs : CoxeterSystem M W) : W := Classical.epsilon fun w => ∀ u, cs.length u ≤ cs.length w

namespace Setting

variable {cs : CoxeterSystem M W} (S : Setting cs)

/-- `c_t`, the product of the commuting reflections `s_i`, `i ∈ I_t`, with `t` read modulo `2`. -/
def c (t : ℤ) : W := ((Finset.univ.filter fun i => S.colour i = (t : ZMod 2)).toList.map cs.simple).prod
/-- The Coxeter number: the order of the Coxeter element `γ = c_0 c_1`. -/
def h : ℕ := orderOf (S.c 0 * S.c 1)

/-- The index `i*` with `w_0 α_i = -α_(i*)`. For finite `W` there is exactly one. -/
def star (i : ι) : ι :=
  @Classical.epsilon ι ⟨i⟩ fun j => (S.ρ (longest cs)).mulVec (simpleRoot i) = -simpleRoot j

/-- `D = mh + 2`: the order of the rotation of the complex, and the degree of the forms. -/
def D (m : ℕ) : ℕ := m * S.h + 2
/-- The action of `W` on `V_ℂ`. -/
def act (w : W) (x : ι → ℂ) : ι → ℂ := ((S.ρ w).map fun r : ℝ => (r : ℂ)).mulVec x

/-! ## The complex of cluster parking functions -/
/-- `F_0 = 1` and `F_(t+1) = F_t c_t` for all integers `t`. -/
def F : ℤ → W
  | Int.ofNat n => ((List.range n).map fun k : ℕ => S.c (k : ℤ)).prod
  | Int.negSucc n => ((List.range (n + 1)).map fun k : ℕ => (S.c (-((k : ℤ) + 1)))⁻¹).prod

/-- A place is a pair `(t, i)` with `i ∈ I_t`. -/
def IsPlace (x : ℤ × ι) : Prop := S.colour x.2 = (x.1 : ZMod 2)
/-- `d_x = F_t α_i` for `x = (t, i)`. -/
def d (x : ℤ × ι) : ι → ℝ := (S.ρ (S.F x.1)).mulVec (simpleRoot x.2)
/-- `l_x = F_t ω_i` for `x = (t, i)`. -/
def l (x : ℤ × ι) : ι → ℝ := (S.ρ (S.F x.1)).mulVec (weight M x.2)
/-- `x[r] = (t + rh, i)` for `x = (t, i)`, with `i*` instead of `i` if `r` is odd. -/
def turn (r : ℤ) (x : ℤ × ι) : ℤ × ι := (x.1 + r * S.h, if Odd r then S.star x.2 else x.2)
/-- The shift `sh x`: the place at the time `t_(x[m]) + 2` with the same index as `x[m]`. -/
def shift (m : ℕ) (x : ℤ × ι) : ℤ × ι := ((S.turn m x).1 + 2, (S.turn m x).2)
/-- The orbit of `x` under the shift. -/
def label (m : ℕ) (x : ℤ × ι) : Set (ℤ × ι) := {y | Relation.EqvGen (fun a b => b = S.shift m a) x y}
/-- An `m`-label: the orbit of a place. Its elements are its lifts. The shift raises the time by `D`, so each window of `D` consecutive times has exactly one lift. -/
def IsLabel (m : ℕ) (a : Set (ℤ × ι)) : Prop := ∃ x, S.IsPlace x ∧ a = S.label m x

/-- The condition for compatible labels, for the ordered pair `(a, b)`: `⟨d_y, l_x⟩ = 0` for the lifts `x` of `a` and `y` of `b` with `0 ≤ t_x - t_y ≤ D - 1`. In
`IsCluster` it is required for both orders. -/
def Compatible (m : ℕ) (a b : Set (ℤ × ι)) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ (S.D m : ℤ) - 1 → ip M (S.d y) (S.l x) = 0

/-- An `m`-cluster: a maximal set of `m`-labels of which any two different ones are compatible. -/
def IsCluster (m : ℕ) (C : Set (Set (ℤ × ι))) : Prop :=
  Maximal (fun C => (∀ a ∈ C, S.IsLabel m a) ∧ C.Pairwise (S.Compatible m)) C

/-- The class `[x; y]` of a pair, for the relation `[sh x; (-1)^m y] = [x; y]`. A class is the set of its pairs. -/
def cls (m : ℕ) (x : ℤ × ι) (y : ι → ℝ) : Set ((ℤ × ι) × (ι → ℝ)) :=
  {p | Relation.EqvGen (fun a b => b = (S.shift m a.1, (-1 : ℝ) ^ m • a.2)) (x, y) p}

/-- The vertices: the classes `[x; y]` of a place `x` and a vector `y ∈ W l_x`. -/
def IsVertex (m : ℕ) (v : Set ((ℤ × ι) × (ι → ℝ))) : Prop :=
  ∃ x w, S.IsPlace x ∧ v = S.cls m x ((S.ρ w).mulVec (S.l x))

/-- The facet `[C, u] = {[a; u l_a] : a a lift in [0, D - 1] of an m-label of C}`. -/
def facet (m : ℕ) (C : Set (Set (ℤ × ι))) (u : W) : Set (Set ((ℤ × ι) × (ι → ℝ))) :=
  {v | ∃ a ∈ C, ∃ x ∈ a, 0 ≤ x.1 ∧ x.1 ≤ (S.D m : ℤ) - 1 ∧ v = S.cls m x ((S.ρ u).mulVec (S.l x))}

/-- The facets of `CPF^(m)(W)`, the complex of cluster parking functions of level `m` of Douvropoulos and Josuat-Vergès. The faces are the subsets of the facets. -/
def IsFacet (m : ℕ) (A : Set (Set ((ℤ × ι) × (ι → ℝ)))) : Prop := ∃ C u, S.IsCluster m C ∧ A = S.facet m C u

/-- The realization `|CPF^(m)(W)|`: the barycentric coordinates `b ≥ 0` with sum one whose support is a face, with the topology of pointwise convergence. The complex is
finite, so this is the usual topology. -/
def realization (m : ℕ) : Set (Set ((ℤ × ι) × (ι → ℝ)) → ℝ) :=
  {b | (∀ v, 0 ≤ b v) ∧ (∃ A, S.IsFacet m A ∧ ∀ v, b v ≠ 0 → v ∈ A) ∧ ∑ᶠ v, b v = 1}

/-- The action of `W` on the vertices: `w [x; y] = [x; w y]`. -/
def actV (w : W) (v : Set ((ℤ × ι) × (ι → ℝ))) : Set ((ℤ × ι) × (ι → ℝ)) :=
  (fun p => (p.1, (S.ρ w).mulVec p.2)) '' v

/-- The rotation of the vertices: `R [x; y] = [x[-1]; -y]`. On the vertices `R^D = 1`, a part of `RotationActs`. -/
def R (v : Set ((ℤ × ι) × (ι → ℝ))) : Set ((ℤ × ι) × (ι → ℝ)) := (fun p => (S.turn (-1) p.1, -p.2)) '' v

end Setting

/-- The automorphism `S_1 [(t, i); y] = [(-t, i); y]`. -/
def S₁ (v : Set ((ℤ × ι) × (ι → ℝ))) : Set ((ℤ × ι) × (ι → ℝ)) := (fun p => ((-p.1.1, p.1.2), p.2)) '' v

end group

/-- The map of the realization that belongs to a map `φ` of the vertices: `∑ b_u u ↦ ∑ b_u φ(u)`. -/
def push {X : Type} (φ : X → X) (b : X → ℝ) : X → ℝ := fun v => ∑ᶠ (u) (_ : φ u = v), b u

/-! ## Equivariant maps and homotopies

`Γ` lists the elements of a group. The element `g` acts by `φ g` on the subspace `X` of `E` and by `ψ g` on the subspace `Y` of `E'`. -/

section equivariant

variable {Γ E E' : Type} [TopologicalSpace E] [TopologicalSpace E']

/-- The group preserves `X`. -/
def Stable (φ : Γ → E → E) (X : Set E) : Prop := ∀ g, ∀ x ∈ X, φ g x ∈ X

/-- `f` is a continuous equivariant map from `X` to `Y`. -/
def IsEquivariantMap (φ : Γ → E → E) (ψ : Γ → E' → E') (X : Set E) (Y : Set E') (f : E → E') : Prop :=
  ContinuousOn f X ∧ Set.MapsTo f X Y ∧ ∀ g, ∀ x ∈ X, f (φ g x) = ψ g (f x)

/-- `f₀` and `f₁` are homotopic through equivariant maps from `X` to `Y`. -/
def EquivariantlyHomotopic (φ : Γ → E → E) (ψ : Γ → E' → E') (X : Set E) (Y : Set E') (f₀ f₁ : E → E') : Prop :=
  ∃ H : ℝ → E → E', ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Set.Icc 0 1 ×ˢ X) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsEquivariantMap φ ψ X Y (H t)) ∧ ∀ x ∈ X, H 0 x = f₀ x ∧ H 1 x = f₁ x

/-- `X` and `Y` are equivariantly homotopy equivalent. -/
def EquivariantlyHomotopyEquivalent (φ : Γ → E → E) (ψ : Γ → E' → E') (X : Set E) (Y : Set E') : Prop :=
  Stable φ X ∧ Stable ψ Y ∧ ∃ (f : E → E') (f' : E' → E), IsEquivariantMap φ ψ X Y f ∧ IsEquivariantMap ψ φ Y X f' ∧
    EquivariantlyHomotopic φ φ X X (f' ∘ f) id ∧ EquivariantlyHomotopic ψ ψ Y Y (f ∘ f') id

/-- `X` and `Y` are equivariantly homeomorphic. -/
def EquivariantlyHomeomorphic (φ : Γ → E → E) (ψ : Γ → E' → E') (X : Set E) (Y : Set E') : Prop :=
  Stable φ X ∧ Stable ψ Y ∧ ∃ (f : E → E') (f' : E' → E), IsEquivariantMap φ ψ X Y f ∧ IsEquivariantMap ψ φ Y X f' ∧
    (∀ x ∈ X, f' (f x) = x) ∧ ∀ y ∈ Y, f (f' y) = y

/-- `Z` is a strong deformation retract of `Y` by an equivariant homotopy, which fixes each point of `Z` at all times. -/
def EquivariantStrongDeformationRetract (ψ : Γ → E' → E') (Z Y : Set E') : Prop :=
  Z ⊆ Y ∧ Stable ψ Z ∧ Stable ψ Y ∧ ∃ H : ℝ → E' → E',
    ContinuousOn (fun p : ℝ × E' => H p.1 p.2) (Set.Icc 0 1 ×ˢ Y) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsEquivariantMap ψ ψ Y Y (H t)) ∧
    (∀ y ∈ Y, H 0 y = y ∧ H 1 y ∈ Z) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Z, H t z = z

end equivariant

namespace Setting

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W} (S : Setting cs)

/-! ## The two actions -/
/-- The number `e^(2πi/D)`. -/
def rootD (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (S.D m : ℂ))

/-- `(w, k)` acts on the complex as `R^k w`. -/
def onComplex (g : W × ℕ) : (Set ((ℤ × ι) × (ι → ℝ)) → ℝ) → Set ((ℤ × ι) × (ι → ℝ)) → ℝ :=
  push fun v => S.R^[g.2] (S.actV g.1 v)

/-- `(w, k)` acts on `V_ℂ` by `x ↦ z^k w x`. For `z = e^(2πi/D)` the number `e^(2πi/D)` acts on the complex as `R`, and for `z = e^(-2πi/D)` it acts there as `R⁻¹`. -/
def onSpace (z : ℂ) (g : W × ℕ) (x : ι → ℂ) : ι → ℂ := z ^ g.2 • S.act g.1 x

/-- `(w, k, s)` acts on the complex as `R^k w`, followed by `S_1` if `s` is true. -/
def onComplexDih (g : W × ℕ × Bool) : (Set ((ℤ × ι) × (ι → ℝ)) → ℝ) → Set ((ℤ × ι) × (ι → ℝ)) → ℝ :=
  push fun v => if g.2.2 then S₁ (S.R^[g.2.1] (S.actV g.1 v)) else S.R^[g.2.1] (S.actV g.1 v)

/-- `(w, k, s)` acts on `V_ℂ` by `x ↦ e^(2πik/D) w x`, followed by complex conjugation if `s` is true. -/
def onSpaceDih (m : ℕ) (g : W × ℕ × Bool) (x : ι → ℂ) : ι → ℂ :=
  if g.2.2 then fun i => (starRingEnd ℂ) ((S.rootD m ^ g.2.1 • S.act g.1 x) i) else S.rootD m ^ g.2.1 • S.act g.1 x

/-- The relations on the vertices that make `W × μ_D` act: `R` commutes with `W`, and `R^D = 1`. -/
def RotationActs (m : ℕ) : Prop :=
  ∀ v, S.IsVertex m v → S.R^[S.D m] v = v ∧ ∀ w, S.R (S.actV w v) = S.actV w (S.R v)

/-- The relations on the vertices that make `W × Dih` act: also `S_1` commutes with `W`, `S_1² = 1` and `S_1 R S_1 = R⁻¹`. -/
def DihedralActs (m : ℕ) : Prop :=
  S.RotationActs m ∧ ∀ v, S.IsVertex m v → S₁ (S₁ v) = v ∧ S₁ (S.R (S₁ (S.R v))) = v ∧ ∀ w, S₁ (S.actV w v) = S.actV w (S₁ v)

/-! ## Good forms -/
/-- A good form for `(W, m)`: a homogeneous `W`-invariant polynomial on `V_ℂ` of degree `D` whose only critical point is `0`. -/
structure IsGoodForm (m : ℕ) (P : MvPolynomial ι ℂ) : Prop where
  /-- `P` is homogeneous of degree `D = mh + 2` -/
  homogeneous : P.IsHomogeneous (S.D m)
  /-- `P` is invariant under `W` -/
  invariant : ∀ w x, eval (S.act w x) P = eval x P
  /-- all partial derivatives of `P` vanish at `x` if and only if `x = 0` -/
  critical : ∀ x : ι → ℂ, (∀ i, eval x (pderiv i P) = 0) ↔ x = 0

/-- The Milnor fibre `{P = 1}`. -/
def fibre (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x | eval x P = 1}
/-- The polynomial `⟨q, q⟩` for a polynomial map `q : V_ℂ → V_ℂ`. -/
def square (_S : Setting cs) (q : ι → MvPolynomial ι ℂ) : MvPolynomial ι ℂ := ∑ i, ∑ j, C (gram M i j : ℂ) * q i * q j

end Setting

/-- The value at `x` of a polynomial map `q : V_ℂ → V_ℂ`. -/
def value {ι : Type} (q : ι → MvPolynomial ι ℂ) (x : ι → ℂ) : ι → ℂ := fun i => eval x (q i)
/-- The point `x` of `V_ℂ` lies in `V`. -/
def IsReal {ι : Type} (x : ι → ℂ) : Prop := ∃ y : ι → ℝ, x = fun i => (y i : ℂ)

end MilnorFibres.Challenge
/-! ## The theorems -/
namespace Palomar
open MilnorFibres.Challenge MvPolynomial

/-- **Theorem 1.1 (Comparison).** Let `W` be a finite irreducible real reflection group with a two-colouring of its diagram, let `m ≥ 2` and `D = mh + 2`. (1) There is a
good form of degree `D`: a `W`-invariant homogeneous polynomial on `V_ℂ` whose only critical point is `0`. (2) The rotation `R` and `W` define an action of `W × μ_D` on
the complex `CPF^(m)(W)` of cluster parking functions. Let `Q` be any good form, and let `e^(2πi/D)` act on the complex as `R` or as `R⁻¹`. Then the realization of
`CPF^(m)(W)` and the Milnor fibre `{Q = 1}` are `W × μ_D`-homotopy equivalent: there are equivariant maps in both directions whose compositions are homotopic to the
identities through equivariant maps. -/
theorem theorem_1_1 :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (S : Setting cs)
    (m : ℕ), 2 ≤ m →
    (∃ P, S.IsGoodForm m P) ∧
    S.RotationActs m ∧
    ∀ Q, S.IsGoodForm m Q → ∀ z, z = S.rootD m ∨ z = (S.rootD m)⁻¹ →
      EquivariantlyHomotopyEquivalent S.onComplex (S.onSpace z) (S.realization m) (Setting.fibre Q) := sorry

/-- **Theorem 1.1, the sentence in brackets.** The diagram of a finite irreducible real reflection group has a two-colouring. This is a standard fact (the diagram is a
tree); it shows that the colouring which the theorems take as given exists. -/
theorem theorem_1_1_colouring :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (_ : CoxeterSystem M W),
    (diagram M).Connected → ∃ colour : ι → ZMod 2, ∀ i j, (diagram M).Adj i j → colour i ≠ colour j := sorry

/-- **The data exist.** For a finite `W` with a connected diagram there are data `Setting`, with the geometric representation as the action. So Theorems 1.1 and 1.2 are about
every finite irreducible real reflection group. This is a standard fact and has no number in the paper. -/
theorem setting_exists :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W),
    (diagram M).Connected → Nonempty (Setting cs) := sorry

/-- **Theorem 1.2 (Even levels).** Let `W` be as in Theorem 1.1, and let `m ≥ 2` be even. There is a `W`-equivariant polynomial map `q : V_ℂ → V_ℂ`, homogeneous of degree
`D/2`, real on `V` and zero only at `0`, with the following properties. (1) `P(x) = ⟨q(x), q(x)⟩` is a good form of degree `D`. (2) The set `Z = {x : q(x) ∈ V, P(x) =
1}`, the inverse image of the unit sphere of `V` under `q`, is a strong deformation retract of `{P = 1}` by a homotopy that commutes with `W × Dih`. (3) `Z` is `W ×
Dih`-homeomorphic to the realization of `CPF^(m)(W)`, where `e^(2πi/D)` acts as `R` and complex conjugation as `S_1`; the statement includes that `W`, `R` and `S_1`
satisfy the relations of `W × Dih` on the vertices. In particular the realization and `{P = 1}` are `W × Dih`-homotopy equivalent. -/
theorem theorem_1_2 :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (S : Setting cs)
    (m : ℕ), 2 ≤ m → Even m →
    ∃ q : ι → MvPolynomial ι ℂ,
      (∀ w x, value q (S.act w x) = S.act w (value q x)) ∧
      (∃ e, 2 * e = S.D m ∧ ∀ i, (q i).IsHomogeneous e) ∧
      (∀ x, IsReal x → IsReal (value q x)) ∧
      (∀ x, value q x = 0 ↔ x = 0) ∧
      S.IsGoodForm m (S.square q) ∧
      S.DihedralActs m ∧
      EquivariantStrongDeformationRetract (S.onSpaceDih m) {x | IsReal (value q x) ∧ eval x (S.square q) = 1}
        (Setting.fibre (S.square q)) ∧
      EquivariantlyHomeomorphic (S.onSpaceDih m) S.onComplexDih {x | IsReal (value q x) ∧ eval x (S.square q) = 1}
        (S.realization m) ∧
      EquivariantlyHomotopyEquivalent S.onComplexDih (S.onSpaceDih m) (S.realization m) (Setting.fibre (S.square q)) := sorry

end Palomar
