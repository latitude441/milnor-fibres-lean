/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.RepresentationTheory.Quiver.FirstArrow
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Idempotents

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/RepresentationTheory/Quiver/PathAlgebra/Basic.lean). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open _root_.Quiver

universe u v w

/-- The path algebra of a quiver `Q` over `k`: the free `k`-module on the paths of `Q`, with
multiplication the concatenation of composable paths in the *later factor first* order, and `0` on
non-composable pairs.
This is a semireducible type synonym so that instance search does not confuse the path
multiplication with the pointwise multiplication of `Finsupp`. -/
@[expose] def pathAlgebra (k : Type w) (Q : Type u) [Zero k] [Quiver.{v} Q] : Type _ :=
  Quiver.TotalPath Q →₀ k

namespace PathAlgebra

section AddCommMonoid

variable {k : Type w} {Q : Type u} [AddCommMonoid k] [Quiver.{v} Q]

noncomputable instance : AddCommMonoid (pathAlgebra k Q) where
  __ := (inferInstance : AddCommMonoid (Quiver.TotalPath Q →₀ k))
  nsmul := fun n f => (inferInstance : SMul ℕ (Quiver.TotalPath Q →₀ k)).smul n f

noncomputable instance : Inhabited (pathAlgebra k Q) :=
  inferInstanceAs (Inhabited (Quiver.TotalPath Q →₀ k))

/-- The basis element of the path algebra attached to a path, with a coefficient. -/
noncomputable def single (x : Quiver.TotalPath Q) (c : k) : pathAlgebra k Q :=
  Finsupp.single x c

/-- A basis path is the corresponding `Finsupp.single`, read through the type synonym. -/
private theorem single_def (x : Quiver.TotalPath Q) (c : k) :
    (single x c : pathAlgebra k Q) = Finsupp.single x c := rfl

/-- A basis path with coefficient zero is zero. -/
@[simp]
theorem single_zero (x : Quiver.TotalPath Q) : (single x (0 : k) : pathAlgebra k Q) = 0 :=
  Finsupp.single_zero x

/-- Additive induction on the path algebra: it suffices to treat `0`, sums, and basis paths. -/
@[elab_as_elim]
theorem induction_linear {motive : pathAlgebra k Q → Prop} (f : pathAlgebra k Q)
    (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (single : ∀ x c, motive (PathAlgebra.single x c)) : motive f :=
  Finsupp.induction_linear (motive := motive) f zero add single

end AddCommMonoid

section Module

variable {k : Type w} {Q : Type u} [Semiring k] [Quiver.{v} Q]

noncomputable instance : Module k (pathAlgebra k Q) where
  __ := (inferInstance : Module k (Quiver.TotalPath Q →₀ k))
  smul := fun r f => (inferInstance : SMul k (Quiver.TotalPath Q →₀ k)).smul r f

/-- Scaling a basis path scales its coefficient. -/
@[simp]
theorem smul_single (r : k) (x : Quiver.TotalPath Q) (c : k) :
    r • (single x c : pathAlgebra k Q) = single x (r * c) :=
  Finsupp.smul_single r x c

end Module

section MulScaffolding

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

section Zero

variable [Zero k]

/-- `Finsupp.single` at an optional index, the zero function at `none`. It spells the product of
two basis paths uniformly: a single path when they are composable, and `0` otherwise. -/
private noncomputable def singleOption (o : Option (Quiver.TotalPath Q)) (c : k) :
    Quiver.TotalPath Q →₀ k :=
  o.elim 0 fun x => Finsupp.single x c

/-- An absent index contributes nothing. -/
@[simp]
private theorem singleOption_none (c : k) : singleOption (Q := Q) none c = 0 := rfl

/-- A present index contributes the corresponding basis path. -/
@[simp]
private theorem singleOption_some (x : Quiver.TotalPath Q) (c : k) :
    singleOption (some x) c = Finsupp.single x c := rfl

/-- The coefficient zero contributes nothing. -/
@[simp]
private theorem singleOption_zero (o : Option (Quiver.TotalPath Q)) :
    singleOption o (0 : k) = 0 := by
  cases o <;> simp

end Zero

/-- `singleOption` is additive in its coefficient. -/
private theorem singleOption_add [AddZeroClass k]
    (o : Option (Quiver.TotalPath Q)) (c d : k) :
    singleOption o (c + d) = singleOption o c + singleOption o d := by
  cases o <;> simp [Finsupp.single_add]

/-- `singleOption` absorbs scalars into its coefficient. -/
private theorem smul_singleOption [MulZeroClass k] (r : k)
    (o : Option (Quiver.TotalPath Q)) (c : k) :
    r • singleOption o c = singleOption o (r * c) := by
  cases o <;> simp [Finsupp.smul_single]

section NonUnitalNonAssoc

variable [NonUnitalNonAssocSemiring k]

/-- The multiplication of the path algebra, at the level of finitely supported functions. -/
private noncomputable def mul' (f g : Quiver.TotalPath Q →₀ k) : Quiver.TotalPath Q →₀ k :=
  f.sum fun x a => g.sum fun y b => singleOption (x.mul? y) (a * b)

/-- The multiplication kills zero on the left. -/
@[simp]
private theorem mul'_zero_left (g : Quiver.TotalPath Q →₀ k) :
    mul' (0 : Quiver.TotalPath Q →₀ k) g = 0 := by
  simp [mul']

/-- The multiplication kills zero on the right. -/
@[simp]
private theorem mul'_zero_right (f : Quiver.TotalPath Q →₀ k) :
    mul' f (0 : Quiver.TotalPath Q →₀ k) = 0 := by
  simp [mul']

/-- The multiplication is additive in its left argument. -/
private theorem mul'_add_left (f₁ f₂ g : Quiver.TotalPath Q →₀ k) :
    mul' (f₁ + f₂) g = mul' f₁ g + mul' f₂ g := by
  refine Finsupp.sum_add_index' (fun x => ?_) fun x a₁ a₂ => ?_
  · simp
  · rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun y _ => by rw [add_mul, singleOption_add]

/-- The multiplication is additive in its right argument. -/
private theorem mul'_add_right (f g₁ g₂ : Quiver.TotalPath Q →₀ k) :
    mul' f (g₁ + g₂) = mul' f g₁ + mul' f g₂ := by
  simp only [mul']
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun x _ =>
    Finsupp.sum_add_index' (fun y => by simp) fun y b₁ b₂ => by
      rw [mul_add, singleOption_add]

/-- The multiplication on basis paths is the partial concatenation of their indices. -/
private theorem mul'_single_single (x y : Quiver.TotalPath Q) (a b : k) :
    mul' (Finsupp.single x a) (Finsupp.single y b) = singleOption (x.mul? y) (a * b) := by
  rw [mul', Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Multiplying an optional basis path by a basis path binds the two indices. -/
private theorem mul'_singleOption_single (o : Option (Quiver.TotalPath Q)) (c : k)
    (y : Quiver.TotalPath Q) (b : k) :
    mul' (singleOption o c) (Finsupp.single y b)
      = singleOption (o.bind fun w => w.mul? y) (c * b) := by
  cases o with
  | none => simp
  | some x => rw [singleOption_some, mul'_single_single, Option.bind_some]

/-- Multiplying a basis path by an optional basis path binds the two indices. -/
private theorem mul'_single_singleOption (x : Quiver.TotalPath Q) (a : k)
    (o : Option (Quiver.TotalPath Q)) (c : k) :
    mul' (Finsupp.single x a) (singleOption o c)
      = singleOption (o.bind fun w => x.mul? w) (a * c) := by
  cases o with
  | none => simp
  | some y => rw [singleOption_some, mul'_single_single, Option.bind_some]

end NonUnitalNonAssoc

section NonUnital

variable [NonUnitalSemiring k]

/-- The multiplication is associative, by associativity of path concatenation. -/
private theorem mul'_assoc (f g t : Quiver.TotalPath Q →₀ k) :
    mul' (mul' f g) t = mul' f (mul' g t) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [mul'_add_left, ih₁, ih₂]
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp only [mul'_add_left, mul'_add_right, ih₁, ih₂]
    | single y b =>
      induction t using Finsupp.induction_linear with
      | zero => simp
      | add t₁ t₂ ih₁ ih₂ => simp only [mul'_add_right, ih₁, ih₂]
      | single z c =>
        rw [mul'_single_single, mul'_single_single, mul'_singleOption_single,
          mul'_single_singleOption, Quiver.TotalPath.mul?_assoc, mul_assoc]

/-- The multiplication is homogeneous in its left argument. -/
private theorem smul_mul' (r : k) (f g : Quiver.TotalPath Q →₀ k) :
    mul' (r • f) g = r • mul' f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [smul_add, mul'_add_left, ih₁, ih₂]
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp only [smul_add, mul'_add_right, ih₁, ih₂]
    | single y b =>
      rw [Finsupp.smul_single, mul'_single_single, mul'_single_single, smul_singleOption,
        smul_eq_mul, mul_assoc]

end NonUnital

end MulScaffolding

section NonUnitalNonAssocSemiring

variable {k : Type w} {Q : Type u} [NonUnitalNonAssocSemiring k] [Quiver.{v} Q]

noncomputable instance : Mul (pathAlgebra k Q) :=
  ⟨fun f g =>
    f.sum fun x a => g.sum fun y b =>
      (x.mul? y).elim 0 fun z => Finsupp.single z (a * b)⟩

/-- The multiplication of the path algebra is `mul'`, read through the type synonym. This is the
only place the identification is used; every product below is computed from it. -/
private theorem mul_def (f g : pathAlgebra k Q) : f * g = mul' f g := rfl

noncomputable instance : NonUnitalNonAssocSemiring (pathAlgebra k Q) where
  left_distrib := by exact mul'_add_right
  right_distrib := by exact mul'_add_left
  zero_mul := by exact mul'_zero_left
  mul_zero := by exact mul'_zero_right

/-- The defining product of two basis paths: their concatenation, later factor first, when they
are composable, and `0` otherwise. -/
@[simp]
theorem single_mul_single (x y : Quiver.TotalPath Q) (a b : k) :
    (single x a * single y b : pathAlgebra k Q)
      = (x.mul? y).elim 0 fun z => single z (a * b) := by
  rw [mul_def, single_def, single_def, mul'_single_single]
  cases x.mul? y <;> rfl

/-- Multiplying two composable basis paths concatenates them, later factor first. -/
theorem single_mul_single_of_comp {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) (r s : k) :
    (single (⟨a, b, p⟩ : Quiver.TotalPath Q) r * single ⟨c, a, q⟩ s : pathAlgebra k Q)
      = single ⟨c, b, q.comp p⟩ (r * s) := by
  rw [single_mul_single, Quiver.TotalPath.mul?_mk, Option.elim_some]

/-- The product of two basis paths that are not composable vanishes. -/
theorem single_mul_single_of_not_composable {x y : Quiver.TotalPath Q} (h : y.2.1 ≠ x.1) (r s : k) :
    (single x r * single y s : pathAlgebra k Q) = 0 := by
  rw [single_mul_single, Quiver.TotalPath.mul?_eq_none h, Option.elim_none]

end NonUnitalNonAssocSemiring

noncomputable instance {k : Type w} {Q : Type u} [NonUnitalSemiring k] [Quiver.{v} Q] :
    NonUnitalSemiring (pathAlgebra k Q) where
  mul_assoc := by exact mul'_assoc

section Semiring

variable {k : Type w} {Q : Type u} [Semiring k] [Quiver.{v} Q]

instance : IsScalarTower k (pathAlgebra k Q) (pathAlgebra k Q) :=
  ⟨by exact fun r f g => smul_mul' r f g⟩

/-- The basis element of the path algebra attached to a path. -/
noncomputable def ofPath (x : Quiver.TotalPath Q) : pathAlgebra k Q :=
  single x 1

/-- A path is the basis element it indexes, with coefficient one. -/
theorem ofPath_eq_single (x : Quiver.TotalPath Q) :
    (ofPath x : pathAlgebra k Q) = single x 1 := (rfl)

/-- A basis path carrying a coefficient is that coefficient acting on the basis element. -/
theorem single_eq_smul_ofPath (x : Quiver.TotalPath Q) (c : k) :
    (single x c : pathAlgebra k Q) = c • ofPath x := by
  rw [ofPath_eq_single, smul_single, mul_one]

/-- Two composable paths multiply to their concatenation, later factor first. -/
@[simp]
theorem ofPath_mul_ofPath_of_comp {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) :
    (ofPath (⟨a, b, p⟩ : Quiver.TotalPath Q) * ofPath ⟨c, a, q⟩ : pathAlgebra k Q)
      = ofPath ⟨c, b, q.comp p⟩ := by
  rw [ofPath_eq_single, ofPath_eq_single, ofPath_eq_single, single_mul_single_of_comp, one_mul]

/-- Two paths that do not meet multiply to zero. -/
@[simp]
theorem ofPath_mul_ofPath_of_not_composable {x y : Quiver.TotalPath Q} (h : y.2.1 ≠ x.1) :
    (ofPath x * ofPath y : pathAlgebra k Q) = 0 := by
  rw [ofPath_eq_single, ofPath_eq_single]
  exact single_mul_single_of_not_composable h 1 1

variable (k) in
/-- The idempotent of the path algebra attached to a vertex: the trivial path at that vertex. -/
noncomputable def vertexIdempotent (v : Q) : pathAlgebra k Q :=
  ofPath ⟨v, v, _root_.Quiver.Path.nil⟩

/-- The vertex idempotent is the basis element of the trivial path, with coefficient one. -/
theorem vertexIdempotent_eq_single (v : Q) :
    vertexIdempotent k v
      = single (⟨v, v, _root_.Quiver.Path.nil⟩ : Quiver.TotalPath Q) (1 : k) := (rfl)

variable (k) in
/-- The vertex idempotent is the basis element of the trivial path at its vertex. -/
theorem vertexIdempotent_eq_ofPath (v : Q) :
    vertexIdempotent k v = ofPath (⟨v, v, _root_.Quiver.Path.nil⟩ : Quiver.TotalPath Q) := (rfl)

/-- The vertex idempotent at the target of a path is a left unit for it. -/
@[simp]
theorem vertexIdempotent_mul_single (x : Quiver.TotalPath Q) (r : k) :
    (vertexIdempotent k x.2.1 * single x r : pathAlgebra k Q) = single x r := by
  rw [vertexIdempotent_eq_single, single_mul_single, Quiver.TotalPath.mul?_nil_left,
    Option.elim_some, one_mul]

/-- The vertex idempotent at the source of a path is a right unit for it. -/
@[simp]
theorem single_mul_vertexIdempotent (x : Quiver.TotalPath Q) (r : k) :
    (single x r * vertexIdempotent k x.1 : pathAlgebra k Q) = single x r := by
  rw [vertexIdempotent_eq_single, single_mul_single, Quiver.TotalPath.mul?_nil_right,
    Option.elim_some, mul_one]

/-- The vertex idempotent at the target of a path is a left unit for its canonical element. -/
@[simp]
theorem vertexIdempotent_mul_ofPath {a b : Q} (p : _root_.Quiver.Path a b) :
    (vertexIdempotent k b * ofPath ⟨a, b, p⟩ : pathAlgebra k Q) = ofPath ⟨a, b, p⟩ :=
  vertexIdempotent_mul_single (k := k) ⟨a, b, p⟩ 1

/-- The vertex idempotent at the source of a path is a right unit for its canonical element. -/
@[simp]
theorem ofPath_mul_vertexIdempotent {a b : Q} (p : _root_.Quiver.Path a b) :
    (ofPath ⟨a, b, p⟩ * vertexIdempotent k a : pathAlgebra k Q) = ofPath ⟨a, b, p⟩ :=
  single_mul_vertexIdempotent (k := k) ⟨a, b, p⟩ 1

/-- A vertex idempotent not at the target of a path annihilates its canonical element on the
left. -/
@[simp]
theorem vertexIdempotent_mul_ofPath_of_ne {v : Q} (x : Quiver.TotalPath Q) (h : v ≠ x.2.1) :
    (vertexIdempotent k v * ofPath x : pathAlgebra k Q) = 0 := by
  rw [vertexIdempotent_eq_single, ofPath_eq_single]
  exact single_mul_single_of_not_composable h.symm 1 1

/-- A vertex idempotent not at the source of a path annihilates its canonical element on the
right. -/
@[simp]
theorem ofPath_mul_vertexIdempotent_of_ne {v : Q} (x : Quiver.TotalPath Q) (h : v ≠ x.1) :
    (ofPath x * vertexIdempotent k v : pathAlgebra k Q) = 0 := by
  rw [ofPath_eq_single, vertexIdempotent_eq_single]
  exact single_mul_single_of_not_composable h 1 1

/-- Distinct vertex idempotents are orthogonal. -/
@[simp]
theorem vertexIdempotent_mul_vertexIdempotent_of_ne {u v : Q} (h : u ≠ v) :
    (vertexIdempotent k u * vertexIdempotent k v : pathAlgebra k Q) = 0 := by
  rw [vertexIdempotent_eq_single, vertexIdempotent_eq_single]
  exact single_mul_single_of_not_composable h.symm 1 1

/-- The vertex idempotents are idempotent. -/
@[simp]
theorem vertexIdempotent_mul_self (v : Q) :
    (vertexIdempotent k v * vertexIdempotent k v : pathAlgebra k Q) = vertexIdempotent k v := by
  rw [vertexIdempotent_eq_single, single_mul_single_of_comp, one_mul, _root_.Quiver.Path.comp_nil]

/-- Over a nonzero base ring, a vertex idempotent is nonzero. -/
@[simp]
theorem vertexIdempotent_ne_zero [Nontrivial k] (v : Q) :
    (vertexIdempotent k v : pathAlgebra k Q) ≠ 0 := by
  rw [vertexIdempotent_eq_single, single_def]
  exact Finsupp.single_ne_zero.2 one_ne_zero

section Unit

variable [Finite Q]

noncomputable instance : One (pathAlgebra k Q) :=
  letI := Fintype.ofFinite Q
  ⟨∑ v : Q, vertexIdempotent k v⟩

/-- The unit of the path algebra is the sum of the vertex idempotents: the vertex idempotents are
a decomposition of the unit. -/
theorem one_def [Fintype Q] : (1 : pathAlgebra k Q) = ∑ v : Q, vertexIdempotent k v :=
  Finset.sum_congr (congrArg (@Finset.univ Q) (Subsingleton.elim _ _)) fun _ _ => rfl

/-- The sum of the vertex idempotents is a left unit on basis paths. -/
private theorem one_mul_single (x : Quiver.TotalPath Q) (r : k) :
    ((1 : pathAlgebra k Q) * single x r : pathAlgebra k Q) = single x r := by
  let := Fintype.ofFinite Q
  rw [one_def, Finset.sum_mul, Finset.sum_eq_single_of_mem x.2.1 (Finset.mem_univ _)]
  · exact vertexIdempotent_mul_single x r
  · intro v _ hv
    exact single_mul_single_of_not_composable (x := ⟨v, v, _root_.Quiver.Path.nil⟩)
      (fun h => hv h.symm) 1 r

/-- The sum of the vertex idempotents is a right unit on basis paths. -/
private theorem single_mul_one (x : Quiver.TotalPath Q) (r : k) :
    (single x r * (1 : pathAlgebra k Q) : pathAlgebra k Q) = single x r := by
  let := Fintype.ofFinite Q
  rw [one_def, Finset.mul_sum, Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
  · exact single_mul_vertexIdempotent x r
  · intro v _ hv
    exact single_mul_single_of_not_composable (y := ⟨v, v, _root_.Quiver.Path.nil⟩) hv r 1

noncomputable instance : Semiring (pathAlgebra k Q) where
  one_mul f := by
    induction f using induction_linear with
    | zero => exact mul_zero _
    | add f₁ f₂ ih₁ ih₂ => rw [mul_add, ih₁, ih₂]
    | single x r => exact one_mul_single x r
  mul_one f := by
    induction f using induction_linear with
    | zero => exact zero_mul _
    | add f₁ f₂ ih₁ ih₂ => rw [add_mul, ih₁, ih₂]
    | single x r => exact single_mul_one x r

end Unit

end Semiring

section Ring

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

noncomputable instance [AddCommGroup k] : AddCommGroup (pathAlgebra k Q) where
  __ := (inferInstance : AddCommGroup (Quiver.TotalPath Q →₀ k))
  toAddCommMonoid := inferInstance
  zsmul := fun n f => (inferInstance : SMul ℤ (Quiver.TotalPath Q →₀ k)).smul n f

noncomputable instance [NonUnitalNonAssocRing k] : NonUnitalNonAssocRing (pathAlgebra k Q) where

noncomputable instance [NonUnitalRing k] : NonUnitalRing (pathAlgebra k Q) where

noncomputable instance [Ring k] [Finite Q] : Ring (pathAlgebra k Q) where

end Ring

section NonUnitalCommSemiring

variable {k : Type w} {Q : Type u} [NonUnitalCommSemiring k] [Quiver.{v} Q]

/-- Over a commutative base the multiplication is homogeneous in its right argument. -/
private theorem mul'_smul (r : k) (f g : Quiver.TotalPath Q →₀ k) :
    mul' f (r • g) = r • mul' f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [smul_add, mul'_add_left, ih₁, ih₂]
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp only [smul_add, mul'_add_right, ih₁, ih₂]
    | single y b =>
      rw [Finsupp.smul_single, mul'_single_single, mul'_single_single, smul_singleOption,
        smul_eq_mul, mul_left_comm]

end NonUnitalCommSemiring

section Algebra

variable {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]

instance : SMulCommClass k (pathAlgebra k Q) (pathAlgebra k Q) :=
  ⟨fun r f g => by exact (mul'_smul r f g).symm⟩

variable [Finite Q]

noncomputable instance : Algebra k (pathAlgebra k Q) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

end Algebra

end PathAlgebra

section Basis

variable (k : Type w) (Q : Type u) [Semiring k] [Quiver.{v} Q]

/-- The paths of `Q` are a `k`-basis of the path algebra. -/
noncomputable def pathAlgebraBasis :
    Module.Basis (Quiver.TotalPath Q) k (pathAlgebra k Q) :=
  Finsupp.basisSingleOne

/-- The path basis consists of the basis paths. -/
@[simp]
theorem coe_pathAlgebraBasis :
    ⇑(pathAlgebraBasis k Q)
      = fun x : Quiver.TotalPath Q => (PathAlgebra.ofPath x : pathAlgebra k Q) :=
  Finsupp.coe_basisSingleOne

/-- The path algebra of a quiver with finitely many paths is a finite `k`-module. -/
instance module_finite_pathAlgebra [Finite (Quiver.TotalPath Q)] :
    Module.Finite k (pathAlgebra k Q) :=
  Module.Finite.of_basis (pathAlgebraBasis k Q)

/-- The paths form a linearly independent family in the path algebra. -/
theorem linearIndependent_ofPath :
    LinearIndependent k (PathAlgebra.ofPath : Quiver.TotalPath Q → pathAlgebra k Q) := by
  simpa only [coe_pathAlgebraBasis] using (pathAlgebraBasis k Q).linearIndependent

variable {k Q}

/-- The coordinates of a basis path for the path basis. -/
@[simp]
theorem pathAlgebraBasis_repr_single (x : Quiver.TotalPath Q) (c : k) :
    (pathAlgebraBasis k Q).repr (PathAlgebra.single x c) = Finsupp.single x c := by
  simp [PathAlgebra.single_eq_smul_ofPath, ← coe_pathAlgebraBasis]

open PathAlgebra in
/-- **The coordinates of `eᵥ f`**: left multiplication by the vertex idempotent at `v` keeps the
coordinates of `f` on the paths ending at `v` and kills the others. -/
@[simp]
theorem pathAlgebraBasis_repr_vertexIdempotent_mul [DecidableEq Q] (v : Q) (f : pathAlgebra k Q)
    (x : Quiver.TotalPath Q) :
    (pathAlgebraBasis k Q).repr (vertexIdempotent k v * f) x =
      if x.2.1 = v then (pathAlgebraBasis k Q).repr f x else 0 := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mul_add, map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single y c =>
    obtain ⟨s, t, p⟩ := y
    by_cases h : t = v
    · subst h
      rw [vertexIdempotent_mul_single (x := ⟨s, t, p⟩)]
      split_ifs with hx
      · rfl
      · rw [pathAlgebraBasis_repr_single, Finsupp.single_eq_of_ne]
        rintro rfl
        exact hx rfl
    · rw [vertexIdempotent_eq_single, single_mul_single_of_not_composable h,
        map_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hx
      · rw [pathAlgebraBasis_repr_single, Finsupp.single_eq_of_ne]
        rintro rfl
        exact h hx
      · rfl

open PathAlgebra in
/-- **The coordinates of `f eᵥ`**: right multiplication by the vertex idempotent at `v` keeps the
coordinates of `f` on the paths starting at `v` and kills the others. -/
@[simp]
theorem pathAlgebraBasis_repr_mul_vertexIdempotent [DecidableEq Q] (v : Q) (f : pathAlgebra k Q)
    (x : Quiver.TotalPath Q) :
    (pathAlgebraBasis k Q).repr (f * vertexIdempotent k v) x =
      if x.1 = v then (pathAlgebraBasis k Q).repr f x else 0 := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_mul, map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single y c =>
    obtain ⟨s, t, p⟩ := y
    by_cases h : s = v
    · subst h
      rw [single_mul_vertexIdempotent (x := ⟨s, t, p⟩)]
      split_ifs with hx
      · rfl
      · rw [pathAlgebraBasis_repr_single, Finsupp.single_eq_of_ne]
        rintro rfl
        exact hx rfl
    · rw [vertexIdempotent_eq_single, single_mul_single_of_not_composable (Ne.symm h),
        map_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hx
      · rw [pathAlgebraBasis_repr_single, Finsupp.single_eq_of_ne]
        rintro rfl
        exact h hx
      · rfl

open PathAlgebra in
/-- **The coordinate on a trivial path is multiplicative.** Concatenation adds lengths, so a
product of basis paths is the trivial path at `v` only when both factors are that same trivial
path (`TauCeti.Quiver.TotalPath.eq_nil_iff_of_mul?_eq_some`); the coordinate of `f * g` on it is
therefore the product of the coordinates of `f` and of `g` on it. -/
@[simp]
theorem pathAlgebraBasis_repr_mul_nil (v : Q) (f g : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (f * g) ⟨v, v, _root_.Quiver.Path.nil⟩
      = (pathAlgebraBasis k Q).repr f ⟨v, v, _root_.Quiver.Path.nil⟩
        * (pathAlgebraBasis k Q).repr g ⟨v, v, _root_.Quiver.Path.nil⟩ := by
  induction f using PathAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [add_mul, map_add, Finsupp.add_apply, h₁, h₂, map_add, Finsupp.add_apply, add_mul]
  | single x c =>
    induction g using PathAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      rw [mul_add, map_add, Finsupp.add_apply, h₁, h₂, map_add, Finsupp.add_apply, mul_add]
    | single y d =>
      rw [single_mul_single, pathAlgebraBasis_repr_single, pathAlgebraBasis_repr_single]
      cases hxy : x.mul? y with
      | none =>
        have hb : ¬(x = (⟨v, v, _root_.Quiver.Path.nil⟩ : Quiver.TotalPath Q) ∧
            y = (⟨v, v, _root_.Quiver.Path.nil⟩ : Quiver.TotalPath Q)) := by
          rintro ⟨rfl, rfl⟩
          exact Quiver.TotalPath.mul?_eq_none_iff.1 hxy rfl
        rw [Option.elim_none, map_zero, Finsupp.zero_apply]
        rcases not_and_or.1 hb with hx | hy
        · rw [Finsupp.single_eq_of_ne' hx, zero_mul]
        · rw [Finsupp.single_eq_of_ne' hy, mul_zero]
      | some z =>
        have hz := Quiver.TotalPath.eq_nil_iff_of_mul?_eq_some (v := v) hxy
        rw [Option.elim_some, pathAlgebraBasis_repr_single]
        by_cases hzv : z = (⟨v, v, _root_.Quiver.Path.nil⟩ : Quiver.TotalPath Q)
        · obtain ⟨hx, hy⟩ := hz.1 hzv
          rw [hzv, hx, hy, Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · rcases not_and_or.1 (mt hz.2 hzv) with hx | hy
          · rw [Finsupp.single_eq_of_ne' hzv, Finsupp.single_eq_of_ne' hx, zero_mul]
          · rw [Finsupp.single_eq_of_ne' hzv, Finsupp.single_eq_of_ne' hy, mul_zero]

end Basis

namespace PathAlgebra

section LiftLinear

variable (k : Type w) {Q : Type u} {B : Type*} [Semiring k] [Quiver.{v} Q]
  [AddCommMonoid B] [Module k B] (F : Quiver.TotalPath Q → B)

/-- The `k`-linear map extending an assignment of module elements to the basis paths. Its
multiplicative upgrade `TauCeti.PathAlgebra.liftNonUnitalAlgHom` is available when the assignment
concatenates composable paths and annihilates products of paths that do not meet. For finite vertex
types, `TauCeti.PathAlgebra.liftAlgHom` also preserves the unit when the trivial paths map to a
decomposition of the target unit. -/
noncomputable def liftLinear : pathAlgebra k Q →ₗ[k] B :=
  (pathAlgebraBasis k Q).constr ℕ F

/-- The linear extension of an assignment agrees with it on the basis paths. -/
@[simp]
theorem liftLinear_ofPath (x : Quiver.TotalPath Q) : liftLinear k F (ofPath x) = F x := by
  have h := (pathAlgebraBasis k Q).constr_basis ℕ F x
  rwa [coe_pathAlgebraBasis] at h

/-- The linear extension of an assignment on a basis path with a coefficient. -/
@[simp]
theorem liftLinear_single (x : Quiver.TotalPath Q) (c : k) :
    liftLinear k F (single x c) = c • F x := by
  rw [single_eq_smul_ofPath, map_smul, liftLinear_ofPath]

end LiftLinear

section LiftLinearOne

variable (k : Type w) {Q : Type u} {B : Type*} [Semiring k] [Quiver.{v} Q]
  [AddCommMonoidWithOne B] [Module k B] (F : Quiver.TotalPath Q → B) [Finite Q]

variable (hone : letI := Fintype.ofFinite Q; ∑ v : Q, F ⟨v, v, _root_.Quiver.Path.nil⟩ = 1)

include hone in
/-- The linear extension of an assignment sending the trivial paths to a decomposition of `1`
preserves the unit. -/
@[simp]
theorem liftLinear_one : liftLinear k F (1 : pathAlgebra k Q) = 1 := by
  let _ := Fintype.ofFinite Q
  rw [one_def, map_sum]
  simp only [vertexIdempotent_eq_single, liftLinear_single, one_smul]
  exact hone

end LiftLinearOne

section NonUnitalExt

variable (k : Type w) {Q : Type u} {B : Type*} [Semiring k] [Quiver.{v} Q]
  [NonUnitalNonAssocSemiring B] [DistribMulAction k B]

/-- Non-unital algebra homomorphisms out of a path algebra are determined by their values
on the basis paths. -/
@[ext high]
theorem nonUnitalAlgHom_ext ⦃f g : pathAlgebra k Q →ₙₐ[k] B⦄
    (h : ∀ x, f (ofPath x) = g (ofPath x)) : f = g := by
  ext a
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c => simp only [single_eq_smul_ofPath, map_smul, h]

end NonUnitalExt

section LiftNonUnital

variable (k : Type w) {Q : Type u} {B : Type*} [Semiring k] [Quiver.{v} Q]
  [NonUnitalNonAssocSemiring B] [Module k B] [IsScalarTower k B B] [SMulCommClass k B B]
  (F : Quiver.TotalPath Q → B)

variable (hcomp : ∀ {a b c : Q} (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path c a),
    F ⟨a, b, p⟩ * F ⟨c, a, q⟩ = F ⟨c, b, q.comp p⟩)
  (hzero : ∀ {x y : Quiver.TotalPath Q}, y.2.1 ≠ x.1 → F x * F y = 0)

include hcomp hzero in
/-- A path assignment respecting concatenation and vanishing on noncomposable products has a
multiplicative linear extension. No finiteness assumption on the vertex type or unit in the
target is required. -/
theorem liftLinear_mul (f g : pathAlgebra k Q) :
    liftLinear k F (f * g) = liftLinear k F f * liftLinear k F g := by
  induction f using PathAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  | single x c =>
    induction g using PathAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
    | single y d =>
      obtain ⟨a, b, p⟩ := x
      obtain ⟨c', a', q⟩ := y
      by_cases hy : a' = a
      · subst hy
        rw [single_mul_single_of_comp, liftLinear_single, liftLinear_single, liftLinear_single,
          smul_mul_smul_comm, hcomp]
      · rw [single_mul_single_of_not_composable hy, map_zero, liftLinear_single, liftLinear_single,
          smul_mul_smul_comm, hzero hy, smul_zero]

/-- Extend a path assignment respecting concatenation and vanishing on noncomposable products
to a non-unital algebra homomorphism. This is the path-algebra analogue of
`MonoidAlgebra.liftMagma`: the quiver may have infinitely many vertices, and the target need not
have a unit or associative multiplication. -/
noncomputable def liftNonUnitalAlgHom : pathAlgebra k Q →ₙₐ[k] B where
  toAddMonoidHom := (liftLinear k F).toAddMonoidHom
  map_smul' := map_smul (liftLinear k F)
  map_mul' := liftLinear_mul k F hcomp hzero

/-- The non-unital lift has the given linear extension as its underlying function. -/
@[simp]
theorem coe_liftNonUnitalAlgHom :
    ⇑(liftNonUnitalAlgHom k F hcomp hzero) = liftLinear k F := (rfl)

/-- The non-unital lift agrees with the assignment on basis paths. -/
@[simp]
theorem liftNonUnitalAlgHom_ofPath (x : Quiver.TotalPath Q) :
    liftNonUnitalAlgHom k F hcomp hzero (ofPath x) = F x :=
  liftLinear_ofPath k F x

/-- The non-unital lift sends a scaled basis path to the scaled assigned value. -/
@[simp]
theorem liftNonUnitalAlgHom_single (x : Quiver.TotalPath Q) (c : k) :
    liftNonUnitalAlgHom k F hcomp hzero (single x c) = c • F x :=
  liftLinear_single k F x c

end LiftNonUnital

section Lift

variable (k : Type w) {Q : Type u} {B : Type*} [CommSemiring k] [Quiver.{v} Q]
  [Semiring B] [Algebra k B] (F : Quiver.TotalPath Q → B)

variable (hcomp : ∀ {a b c : Q} (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path c a),
    F ⟨a, b, p⟩ * F ⟨c, a, q⟩ = F ⟨c, b, q.comp p⟩)
  (hzero : ∀ {x y : Quiver.TotalPath Q}, y.2.1 ≠ x.1 → F x * F y = 0)

variable [Finite Q]
  (hone : letI := Fintype.ofFinite Q; ∑ v : Q, F ⟨v, v, _root_.Quiver.Path.nil⟩ = 1)

include hcomp hzero hone in
/-- **The universal property of the path algebra**: an assignment `F` of elements of a `k`-algebra
`B` to the basis paths extends to a `k`-algebra homomorphism `kQ →ₐ[k] B` as soon as it turns the
three defining products of `kQ` into products in `B` — composable paths concatenate (`hcomp`,
later factor first, as `TauCeti.PathAlgebra.single_mul_single_of_comp` multiplies them), paths that
do not meet annihilate one another (`hzero`), and the trivial paths give a decomposition of the
unit (`hone`), as `TauCeti.PathAlgebra.one_def` says of the vertex idempotents. -/
noncomputable def liftAlgHom : pathAlgebra k Q →ₐ[k] B :=
  AlgHom.ofLinearMap (liftLinear k F) (liftLinear_one k F hone)
    (map_mul (liftNonUnitalAlgHom k F hcomp hzero))

/-- **The lift extends the assignment**: a basis path goes to the element it was assigned. -/
@[simp]
theorem liftAlgHom_ofPath (x : Quiver.TotalPath Q) :
    liftAlgHom k F hcomp hzero hone (ofPath x) = F x :=
  liftLinear_ofPath k F x

/-- Forgetting the unit condition on the unital lift gives the non-unital lift. -/
@[simp]
theorem coe_liftAlgHom :
    (liftAlgHom k F hcomp hzero hone : pathAlgebra k Q →ₙₐ[k] B) =
      liftNonUnitalAlgHom k F hcomp hzero :=
  nonUnitalAlgHom_ext k fun x ↦
    (liftAlgHom_ofPath k F hcomp hzero hone x).trans
      (liftNonUnitalAlgHom_ofPath k F hcomp hzero x).symm

/-- The lift is `k`-linear, so a scaled basis path scales the element it was assigned. -/
@[simp]
theorem liftAlgHom_single (x : Quiver.TotalPath Q) (c : k) :
    liftAlgHom k F hcomp hzero hone (single x c) = c • F x :=
  liftLinear_single k F x c

/-- **Algebra homomorphisms out of a path algebra are determined by their values on the paths.**
This is `TauCeti.PathAlgebra.liftAlgHom_unique` in the form which
compares two given homomorphisms, with no assignment `F` to name. -/
@[ext high]
theorem algHom_ext ⦃f g : pathAlgebra k Q →ₐ[k] B⦄ (h : ∀ x, f (ofPath x) = g (ofPath x)) :
    f = g :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun
    (nonUnitalAlgHom_ext k (f := f.toNonUnitalAlgHom) (g := g.toNonUnitalAlgHom) h) x

/-- **Algebra isomorphisms out of a path algebra are determined by their values on the paths.** -/
@[ext high]
theorem algEquiv_ext ⦃f g : pathAlgebra k Q ≃ₐ[k] B⦄
    (h : ∀ x, f (ofPath x) = g (ofPath x)) : f = g :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext k h)

end Lift

end PathAlgebra

namespace PathAlgebra

section Arrow

variable {k : Type w} {Q : Type u} [Semiring k] [Quiver.{v} Q]

/-- The path-algebra element attached to an arrow. -/
noncomputable def ofArrow {a b : Q} (e : a ⟶ b) : pathAlgebra k Q :=
  ofPath ⟨a, b, e.toPath⟩

/-- An arrow is the basis element indexed by its length-one path. -/
@[simp]
theorem ofArrow_eq_ofPath {a b : Q} (e : a ⟶ b) :
    (ofArrow e : pathAlgebra k Q) = ofPath ⟨a, b, e.toPath⟩ := (rfl)

/-- **Extending a path by an arrow.** In the later-factor-first convention the new arrow is the
left factor, so the product is the path with that arrow consed on. -/
theorem ofArrow_mul_ofPath {a b c : Q} (e : b ⟶ c) (p : _root_.Quiver.Path a b) :
    (ofArrow e : pathAlgebra k Q) * ofPath ⟨a, b, p⟩ = ofPath ⟨a, c, p.cons e⟩ := by
  rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, _root_.Quiver.Path.comp_toPath_eq_cons]

end Arrow

section ArrowCoordinates

variable {k : Type w} {Q : Type u} [Semiring k] [Quiver.{v} Q]

/-- The coordinates of an arrow times a basis path: the basis path extended by the arrow. This is
not a `simp` lemma, since `TauCeti.PathAlgebra.ofArrow_eq_ofPath` rewrites its left-hand side. -/
theorem pathAlgebraBasis_repr_ofArrow_mul_single {i j s : Q} (b : i ⟶ j)
    (p : _root_.Quiver.Path s i) (c : k) :
    (pathAlgebraBasis k Q).repr (ofArrow b * single ⟨s, i, p⟩ c) =
      Finsupp.single (⟨s, j, p.cons b⟩ : Quiver.TotalPath Q) c := by
  rw [ofArrow_eq_ofPath, ofPath_eq_single, single_mul_single_of_comp, one_mul,
    _root_.Quiver.Path.comp_toPath_eq_cons, pathAlgebraBasis_repr_single]

/-- The simp-normal form of `TauCeti.PathAlgebra.pathAlgebraBasis_repr_ofArrow_mul_single`, in
which `TauCeti.PathAlgebra.ofArrow_eq_ofPath` has written the arrow as its length-one path. -/
@[simp]
theorem pathAlgebraBasis_repr_ofPath_toPath_mul_single {i j s : Q} (b : i ⟶ j)
    (p : _root_.Quiver.Path s i) (c : k) :
    (pathAlgebraBasis k Q).repr (ofPath ⟨i, j, b.toPath⟩ * single ⟨s, i, p⟩ c) =
      Finsupp.single (⟨s, j, p.cons b⟩ : Quiver.TotalPath Q) c :=
  pathAlgebraBasis_repr_ofArrow_mul_single b p c

/-- **Reading off a coordinate through the last arrow**: the coordinate of `b f` on the path `q`
followed by `b` is the coordinate of `f` on `q`. -/
theorem pathAlgebraBasis_repr_ofArrow_mul_cons {i j s : Q} (b : i ⟶ j)
    (q : _root_.Quiver.Path s i) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (ofArrow b * f) ⟨s, j, q.cons b⟩ =
      (pathAlgebraBasis k Q).repr f ⟨s, i, q⟩ := by
  classical
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mul_add, map_add, Finsupp.add_apply, hf, hg]
  | single y c =>
    obtain ⟨s', t', p'⟩ := y
    by_cases h : t' = i
    · subst h
      rw [pathAlgebraBasis_repr_ofArrow_mul_single, pathAlgebraBasis_repr_single]
      simp only [Finsupp.single_apply, Quiver.TotalPath.mk_cons_eq_mk_cons_iff, and_true]
    · rw [ofArrow_eq_ofPath, ofPath_eq_single, single_mul_single_of_not_composable h,
        map_zero, Finsupp.coe_zero, Pi.zero_apply, pathAlgebraBasis_repr_single,
        Finsupp.single_eq_of_ne]
      intro he
      exact h (congrArg (fun x : Quiver.TotalPath Q => x.2.1) he).symm

/-- The simp-normal form of `TauCeti.PathAlgebra.pathAlgebraBasis_repr_ofArrow_mul_cons`, in which
`TauCeti.PathAlgebra.ofArrow_eq_ofPath` has written the arrow as its length-one path. -/
@[simp]
theorem pathAlgebraBasis_repr_ofPath_toPath_mul_cons {i j s : Q} (b : i ⟶ j)
    (q : _root_.Quiver.Path s i) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (ofPath ⟨i, j, b.toPath⟩ * f) ⟨s, j, q.cons b⟩ =
      (pathAlgebraBasis k Q).repr f ⟨s, i, q⟩ :=
  pathAlgebraBasis_repr_ofArrow_mul_cons b q f

/-- A path ending in the arrow `b` has coordinate zero in `b' f` for every other arrow `b'` with
the same target. -/
theorem pathAlgebraBasis_repr_ofArrow_mul_cons_of_ne {i i' j s : Q} (b : i ⟶ j) (b' : i' ⟶ j)
    (hb : (⟨i', b'⟩ : Σ a, a ⟶ j) ≠ ⟨i, b⟩) (q : _root_.Quiver.Path s i) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (ofArrow b' * f) ⟨s, j, q.cons b⟩ = 0 := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mul_add, map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single y c =>
    obtain ⟨s', t', p'⟩ := y
    by_cases h : t' = i'
    · subst h
      rw [pathAlgebraBasis_repr_ofArrow_mul_single, Finsupp.single_eq_of_ne]
      intro he
      exact hb (Quiver.TotalPath.mk_cons_eq_mk_cons_iff.1 he).2.symm
    · rw [ofArrow_eq_ofPath, ofPath_eq_single, single_mul_single_of_not_composable h,
        map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- The simp-normal form of `TauCeti.PathAlgebra.pathAlgebraBasis_repr_ofArrow_mul_cons_of_ne`, in
which `TauCeti.PathAlgebra.ofArrow_eq_ofPath` has written the arrow `b'` as its length-one path. -/
@[simp]
theorem pathAlgebraBasis_repr_ofPath_toPath_mul_cons_of_ne {i i' j s : Q} (b : i ⟶ j)
    (b' : i' ⟶ j) (hb : (⟨i', b'⟩ : Σ a, a ⟶ j) ≠ ⟨i, b⟩) (q : _root_.Quiver.Path s i)
    (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (ofPath ⟨i', j, b'.toPath⟩ * f) ⟨s, j, q.cons b⟩ = 0 :=
  pathAlgebraBasis_repr_ofArrow_mul_cons_of_ne b b' hb q f

/-- The coordinates of a basis path times an arrow: the arrow followed by the basis path. This is
not a `simp` lemma, since `TauCeti.PathAlgebra.ofArrow_eq_ofPath` rewrites its left-hand side. -/
theorem pathAlgebraBasis_repr_single_mul_ofArrow {i j t : Q} (a : i ⟶ j)
    (p : _root_.Quiver.Path j t) (c : k) :
    (pathAlgebraBasis k Q).repr (single ⟨j, t, p⟩ c * ofArrow a) =
      Finsupp.single (⟨i, t, a.toPath.comp p⟩ : Quiver.TotalPath Q) c := by
  rw [ofArrow_eq_ofPath, ofPath_eq_single, single_mul_single_of_comp, mul_one,
    pathAlgebraBasis_repr_single]

/-- The simp-normal form of `TauCeti.PathAlgebra.pathAlgebraBasis_repr_single_mul_ofArrow`, in
which `TauCeti.PathAlgebra.ofArrow_eq_ofPath` has written the arrow as its length-one path. -/
@[simp]
theorem pathAlgebraBasis_repr_single_mul_ofPath_toPath {i j t : Q} (a : i ⟶ j)
    (p : _root_.Quiver.Path j t) (c : k) :
    (pathAlgebraBasis k Q).repr (single ⟨j, t, p⟩ c * ofPath ⟨i, j, a.toPath⟩) =
      Finsupp.single (⟨i, t, a.toPath.comp p⟩ : Quiver.TotalPath Q) c :=
  pathAlgebraBasis_repr_single_mul_ofArrow a p c

/-- **Reading off a coordinate through the first arrow**: the coordinate of `f a` on the arrow `a`
followed by the path `q` is the coordinate of `f` on `q`. -/
theorem pathAlgebraBasis_repr_mul_ofArrow_toPath_comp {i j t : Q} (a : i ⟶ j)
    (q : _root_.Quiver.Path j t) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (f * ofArrow a) ⟨i, t, a.toPath.comp q⟩ =
      (pathAlgebraBasis k Q).repr f ⟨j, t, q⟩ := by
  classical
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_mul, map_add, Finsupp.add_apply, hf, hg]
  | single y c =>
    obtain ⟨s', t', p'⟩ := y
    by_cases h : s' = j
    · subst h
      rw [pathAlgebraBasis_repr_single_mul_ofArrow, pathAlgebraBasis_repr_single]
      simp only [Finsupp.single_apply, Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff,
        and_true]
    · rw [ofArrow_eq_ofPath, ofPath_eq_single, single_mul_single_of_not_composable (Ne.symm h),
        map_zero, Finsupp.coe_zero, Pi.zero_apply, pathAlgebraBasis_repr_single,
        Finsupp.single_eq_of_ne]
      intro he
      exact h (congrArg (fun x : Quiver.TotalPath Q => x.1) he).symm

/-- The simp-normal form of `TauCeti.PathAlgebra.pathAlgebraBasis_repr_mul_ofArrow_toPath_comp`, in
which `TauCeti.PathAlgebra.ofArrow_eq_ofPath` has written the arrow as its length-one path. -/
@[simp]
theorem pathAlgebraBasis_repr_mul_ofPath_toPath_toPath_comp {i j t : Q} (a : i ⟶ j)
    (q : _root_.Quiver.Path j t) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (f * ofPath ⟨i, j, a.toPath⟩) ⟨i, t, a.toPath.comp q⟩ =
      (pathAlgebraBasis k Q).repr f ⟨j, t, q⟩ :=
  pathAlgebraBasis_repr_mul_ofArrow_toPath_comp a q f

/-- A path beginning with the arrow `a` has coordinate zero in `f a'` for every other arrow `a'`
with the same source. -/
theorem pathAlgebraBasis_repr_mul_ofArrow_toPath_comp_of_ne {i j j' t : Q} (a : i ⟶ j)
    (a' : i ⟶ j') (ha : (⟨j', a'⟩ : Σ c, i ⟶ c) ≠ ⟨j, a⟩) (q : _root_.Quiver.Path j t)
    (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (f * ofArrow a') ⟨i, t, a.toPath.comp q⟩ = 0 := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_mul, map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single y c =>
    obtain ⟨s', t', p'⟩ := y
    by_cases h : s' = j'
    · subst h
      rw [pathAlgebraBasis_repr_single_mul_ofArrow, Finsupp.single_eq_of_ne]
      intro he
      exact ha (Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff.1 he.symm).2
    · rw [ofArrow_eq_ofPath, ofPath_eq_single, single_mul_single_of_not_composable (Ne.symm h),
        map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- The simp-normal form of
`TauCeti.PathAlgebra.pathAlgebraBasis_repr_mul_ofArrow_toPath_comp_of_ne`, in which
`TauCeti.PathAlgebra.ofArrow_eq_ofPath` has written the arrow `a'` as its length-one path. -/
@[simp]
theorem pathAlgebraBasis_repr_mul_ofPath_toPath_toPath_comp_of_ne {i j j' t : Q} (a : i ⟶ j)
    (a' : i ⟶ j') (ha : (⟨j', a'⟩ : Σ c, i ⟶ c) ≠ ⟨j, a⟩) (q : _root_.Quiver.Path j t)
    (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (f * ofPath ⟨i, j', a'.toPath⟩) ⟨i, t, a.toPath.comp q⟩ = 0 :=
  pathAlgebraBasis_repr_mul_ofArrow_toPath_comp_of_ne a a' ha q f

/-- **Uniqueness of the first-arrow decomposition.** A sum `∑_{a : i ⟶ j} f_a a` vanishes exactly
when each `f_a` is killed by the vertex idempotent at the target of `a`: distinct arrows `a` out of
`i` followed by paths `q` are distinct basis paths. Only the part `f_a eⱼ` of `f_a` on paths
starting at `j` contributes to `f_a a`. -/
theorem sum_mul_ofArrow_eq_zero_iff {i : Q} [Fintype ((j : Q) × (i ⟶ j))]
    {f : (j : Q) × (i ⟶ j) → pathAlgebra k Q} :
    ∑ a, f a * ofArrow a.2 = 0 ↔ ∀ a, f a * vertexIdempotent k a.1 = 0 := by
  classical
  constructor
  · intro h a
    refine (pathAlgebraBasis k Q).repr.injective (Finsupp.ext fun x => ?_)
    obtain ⟨s, t, q⟩ := x
    rw [pathAlgebraBasis_repr_mul_vertexIdempotent, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hs
    · subst hs
      have h' := congrArg (fun F => (pathAlgebraBasis k Q).repr F ⟨i, t, a.2.toPath.comp q⟩) h
      simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at h'
      rw [Finset.sum_eq_single a, pathAlgebraBasis_repr_mul_ofArrow_toPath_comp] at h'
      · exact h'
      · intro a' _ ha'
        exact pathAlgebraBasis_repr_mul_ofArrow_toPath_comp_of_ne a.2 a'.2 ha' q _
      · simp
    · rfl
  · intro h
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ofArrow_eq_ofPath, ← vertexIdempotent_mul_ofPath, ← mul_assoc, h, zero_mul]

end ArrowCoordinates

section Generate

variable {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]

/-- The vertex idempotents and arrows generate the path algebra. Vertex idempotents are necessary:
arrows alone do not generate the path algebra of, for example, a discrete multi-vertex quiver. -/
theorem adjoin_vertexIdempotents_union_arrows :
    Algebra.adjoin k
        (Set.range (vertexIdempotent k) ∪
          Set.range fun e : Σ a b : Q, a ⟶ b => ofArrow e.2.2) =
      ⊤ := by
  set S := Algebra.adjoin k
    (Set.range (vertexIdempotent k) ∪ Set.range fun e : Σ a b : Q, a ⟶ b => ofArrow e.2.2)
  have ofPath_mem (x : Quiver.TotalPath Q) : ofPath x ∈ S := by
    obtain ⟨a, b, p⟩ := x
    induction p with
    | nil => exact Algebra.subset_adjoin (.inl ⟨a, rfl⟩)
    | @cons b c p e ih =>
      rw [← ofArrow_mul_ofPath]
      exact S.mul_mem (Algebra.subset_adjoin (.inr ⟨⟨b, c, e⟩, rfl⟩)) ih
  refine Algebra.eq_top_iff.2 fun f => ?_
  induction f using induction_linear with
  | zero => exact S.zero_mem
  | add f g hf hg => exact S.add_mem hf hg
  | single x c => exact single_eq_smul_ofPath x c ▸ S.smul_mem (ofPath_mem x) c

end Generate

end PathAlgebra

end TauCeti
