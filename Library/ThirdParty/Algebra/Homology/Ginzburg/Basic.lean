/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Derivation
public import Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Map
public import Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Grading
public import Library.ThirdParty.RepresentationTheory.Quiver.Preprojective.Basic
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Library.ThirdParty.Algebra.Module.GradedModule.Internal
public import Library.ThirdParty.LinearAlgebra.Graded.ExtendByZero

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/Ginzburg/Basic.lean). -/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra

universe u v w

/-- The arrows of the Ginzburg quiver of `Q`: the arrows of the doubled quiver
`Quiver.Symmetrify Q`, together with one extra loop at every vertex. -/
inductive GinzburgHom (Q : Type u) [Quiver.{v} Q] : Q → Q → Type _
  /-- An arrow of the doubled quiver, whose arrows `i ⟶ j` are by definition the arrows of `Q` in
  either direction.  `TauCeti.ginzburgOf` is the resulting inclusion of `Quiver.Symmetrify Q`. -/
  | double {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : GinzburgHom Q i j
  /-- The extra loop at a vertex. -/
  | loop (i : Q) : GinzburgHom Q i i

/-- The **Ginzburg quiver** of `Q`: the doubled quiver with one extra loop adjoined at every
vertex.  Its vertices are those of `Q`, and its arrows are `TauCeti.GinzburgHom`. -/
@[expose]
def GinzburgQuiver (Q : Type u) : Type u := Q

variable {Q : Type u} [Quiver.{v} Q]

instance instQuiverGinzburgQuiver : Quiver (GinzburgQuiver Q) := ⟨GinzburgHom Q⟩

instance instFiniteGinzburgQuiver [Finite Q] : Finite (GinzburgQuiver Q) :=
  inferInstanceAs (Finite Q)

/-- The inclusion of the doubled quiver in the Ginzburg quiver, the identity on vertices. -/
@[expose]
def ginzburgOf : Symmetrify Q ⥤q GinzburgQuiver Q where
  obj v := v
  map a := GinzburgHom.double a

@[simp]
theorem ginzburgOf_map {i j : Symmetrify Q} (a : i ⟶ j) :
    ginzburgOf.map a = GinzburgHom.double a := rfl

/-- The doubled-quiver inclusion is the identity on vertices. -/
@[simp]
theorem ginzburgOf_obj (v : Symmetrify Q) : ginzburgOf.obj v = v := rfl

/-- The inclusion of the doubled quiver in the Ginzburg quiver is bijective on vertices. -/
theorem ginzburgOf_obj_bijective : Function.Bijective (ginzburgOf (Q := Q)).obj :=
  Function.bijective_id

/-- The **cohomological degree** of an arrow of the Ginzburg quiver: the doubled arrows sit in
degree `0` and the adjoined loops in degree `-1`. -/
def ginzburgTwoDegree : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ
  | _, _, .double _ => 0
  | _, _, .loop _ => -1

/-- The **Adams degree** of an arrow of the Ginzburg quiver: the doubled arrows sit in degree `1`
and the adjoined loops in degree `2`, the degrees for which the differential below is homogeneous
of degree `0`. -/
def ginzburgTwoAdamsDegree : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℕ
  | _, _, .double _ => 1
  | _, _, .loop _ => 2

@[simp]
theorem ginzburgTwoDegree_double {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    ginzburgTwoDegree (GinzburgHom.double a) = 0 := by
  simp [ginzburgTwoDegree]

@[simp]
theorem ginzburgTwoDegree_loop (i : Q) : ginzburgTwoDegree (GinzburgHom.loop i) = -1 := by
  simp [ginzburgTwoDegree]

@[simp]
theorem ginzburgTwoAdamsDegree_double {i j : Q}
    (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    ginzburgTwoAdamsDegree (GinzburgHom.double a) = 1 := by
  simp [ginzburgTwoAdamsDegree]

@[simp]
theorem ginzburgTwoAdamsDegree_loop (i : Q) : ginzburgTwoAdamsDegree (GinzburgHom.loop i) = 2 := by
  simp [ginzburgTwoAdamsDegree]

/-- The cohomological degree pulled back along `TauCeti.ginzburgOf` is the constant weight `0`.
This is `TauCeti.ginzburgTwoDegree_double` for an arrow of `Quiver.Symmetrify Q`, whose type is
only definitionally the sum type that lemma is stated for. -/
private theorem ginzburgTwoDegree_ginzburgOf_map {a b : Symmetrify Q} (e : a ⟶ b) :
    ginzburgTwoDegree (ginzburgOf.map e) = 0 :=
  ginzburgTwoDegree_double e

section Map

variable (k : Type w) [CommSemiring k] [Finite Q]

/-- The homomorphism from the doubled path algebra to the Ginzburg path algebra induced by
`TauCeti.ginzburgOf`. -/
noncomputable def ginzburgMap :
    pathAlgebra k (Symmetrify Q) →ₐ[k] pathAlgebra k (GinzburgQuiver Q) :=
  mapAlgHom k ginzburgOf ginzburgOf_obj_bijective

/-- The induced homomorphism sends a doubled-quiver arrow to the corresponding doubled arrow of
the Ginzburg quiver. -/
theorem ginzburgMap_ofArrow {i j : Symmetrify Q} (a : i ⟶ j) :
    ginzburgMap k (ofArrow a) = ofArrow (GinzburgHom.double a) := by
  rw [ginzburgMap, mapAlgHom_ofArrow, ginzburgOf_map]
  rfl

/-- The induced homomorphism sends a doubled-quiver path to its image in the Ginzburg quiver. -/
@[simp]
theorem ginzburgMap_ofPath (x : Quiver.TotalPath (Symmetrify Q)) :
    ginzburgMap k (ofPath x) = ofPath (ginzburgOf.mapTotalPath x) := by
  rw [ginzburgMap, mapAlgHom_ofPath]

@[simp]
theorem ginzburgMap_doubledVertexIdempotent (v : Q) :
    ginzburgMap k (doubledVertexIdempotent k v) =
      vertexIdempotent (Q := GinzburgQuiver Q) k v := by
  rw [doubledVertexIdempotent_def, ginzburgMap, mapAlgHom_vertexIdempotent, ginzburgOf_obj,
    symmetrify_of_obj]

/-- The inclusion of the path algebra of `Q` in the path algebra of the Ginzburg quiver, sending
every arrow of `Q` to the corresponding original arrow. -/
noncomputable def ginzburgOriginalMap : pathAlgebra k Q →ₐ[k] pathAlgebra k (GinzburgQuiver Q) :=
  (ginzburgMap k).comp (mapAlgHom k Symmetrify.of symmetrify_of_obj_bijective)

/-- The inclusion sends an arrow of `Q` to the corresponding original arrow of the Ginzburg
quiver. Deliberately not a `simp` lemma: `TauCeti.PathAlgebra.ofArrow_eq_ofPath` already normalizes
its left-hand side, and `TauCeti.ginzburgOriginalMap_ofPath_toPath` is the `simp` form. -/
theorem ginzburgOriginalMap_ofArrow {i j : Q} (a : i ⟶ j) :
    ginzburgOriginalMap k (ofArrow a) = ofArrow (GinzburgHom.double (Sum.inl a)) := by
  rw [ginzburgOriginalMap, AlgHom.comp_apply, mapAlgHom_ofArrow, ginzburgMap_ofArrow,
    Symmetrify.of_map]
  rfl

/-- The inclusion sends the one-arrow path to the corresponding original arrow. -/
@[simp]
theorem ginzburgOriginalMap_ofPath_toPath {i j : Q} (a : i ⟶ j) :
    ginzburgOriginalMap k (ofPath ⟨i, j, a.toPath⟩) =
      ofArrow (GinzburgHom.double (Sum.inl a)) := by
  simpa only [ofArrow_eq_ofPath] using ginzburgOriginalMap_ofArrow k a

@[simp]
theorem ginzburgOriginalMap_vertexIdempotent (v : Q) :
    ginzburgOriginalMap k (vertexIdempotent k v) =
      vertexIdempotent (Q := GinzburgQuiver Q) k v := by
  rw [ginzburgOriginalMap, AlgHom.comp_apply, mapAlgHom_vertexIdempotent,
    ← doubledVertexIdempotent_def, ginzburgMap_doubledVertexIdempotent]

/-- **The doubled path algebra lands in cohomological degree `0`**: it is generated by the arrows
of the doubled quiver, all of which are of degree `0`. -/
theorem ginzburgMap_mem_gradeBy_ginzburgTwoDegree (x : pathAlgebra k (Symmetrify Q)) :
    ginzburgMap k x ∈ gradeBy k ginzburgTwoDegree 0 := by
  apply mapAlgHom_mem_gradeBy k ginzburgOf ginzburgOf_obj_bijective ginzburgTwoDegree
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => exact add_mem hx hy
  | single y c =>
      obtain ⟨a, b, p⟩ := y
      exact single_mem_gradeBy_of_addWeight
        (by simp only [ginzburgTwoDegree_ginzburgOf_map, _root_.Quiver.Path.addWeight_const,
          smul_zero]) c

end Map

section Differential

variable (k : Type w) [CommRing k] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The relator assigned to an arrow in the two-dimensional Ginzburg differential: it is zero on
doubled arrows and the local preprojective relator at the vertex of an adjoined loop. -/
noncomputable def ginzburgTwoArrowRelator :
    ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → pathAlgebra k (GinzburgQuiver Q)
  | _, _, .double _ => 0
  | _, _, .loop i => ginzburgMap k (localPreprojectiveRelator k i)

@[simp]
theorem ginzburgTwoArrowRelator_double {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    ginzburgTwoArrowRelator k (GinzburgHom.double a) = 0 := by
  simp [ginzburgTwoArrowRelator]

@[simp]
theorem ginzburgTwoArrowRelator_loop (i : Q) :
    ginzburgTwoArrowRelator k (GinzburgHom.loop i) =
      ginzburgMap k (localPreprojectiveRelator k i) := by
  simp [ginzburgTwoArrowRelator]

private theorem vertexIdempotent_mul_ginzburgTwoArrowRelator {i j : Q}
    (e : GinzburgHom Q i j) :
    (vertexIdempotent k j : pathAlgebra k (GinzburgQuiver Q)) * ginzburgTwoArrowRelator k e =
      ginzburgTwoArrowRelator k e := by
  cases e with
  | double a => simp [ginzburgTwoArrowRelator]
  | loop =>
      have h := congrArg (ginzburgMap (Q := Q) k)
        (doubledVertexIdempotent_mul_localPreprojectiveRelator (Q := Q) k i)
      rw [map_mul, ginzburgMap_doubledVertexIdempotent (Q := Q)] at h
      simpa [ginzburgTwoArrowRelator] using h

private theorem ginzburgTwoArrowRelator_mul_vertexIdempotent {i j : Q}
    (e : GinzburgHom Q i j) :
    ginzburgTwoArrowRelator k e * (vertexIdempotent k i : pathAlgebra k (GinzburgQuiver Q)) =
      ginzburgTwoArrowRelator k e := by
  cases e with
  | double a => simp [ginzburgTwoArrowRelator]
  | loop =>
      have h := congrArg (ginzburgMap (Q := Q) k)
        (localPreprojectiveRelator_mul_doubledVertexIdempotent (Q := Q) k i)
      rw [map_mul, ginzburgMap_doubledVertexIdempotent (Q := Q)] at h
      simpa [ginzburgTwoArrowRelator] using h

/-- **The two-dimensional Ginzburg differential** of `Q`: the degree `+1` graded derivation which
kills the doubled arrows and sends the loop `t_i` to the local preprojective relator `ρ_i`. -/
noncomputable def ginzburgTwoDifferential :
    pathAlgebra k (GinzburgQuiver Q) →ₗ[k] pathAlgebra k (GinzburgQuiver Q) :=
  liftDerivation k ginzburgTwoDegree (ginzburgTwoArrowRelator k)

@[simp]
theorem ginzburgTwoDifferential_vertexIdempotent (v : GinzburgQuiver Q) :
    ginzburgTwoDifferential k (vertexIdempotent k v) = 0 := by
  rw [ginzburgTwoDifferential, liftDerivation_vertexIdempotent]

/-- **The two-dimensional Ginzburg Leibniz rule against an arrow.** -/
theorem ginzburgTwoDifferential_ofArrow_mul {i j : GinzburgQuiver Q} (e : i ⟶ j)
    (z : pathAlgebra k (GinzburgQuiver Q)) :
    ginzburgTwoDifferential k (ofArrow e * z) =
      ginzburgTwoArrowRelator k e * z +
        (ginzburgTwoDegree e).negOnePow • (ofArrow e * ginzburgTwoDifferential k z) := by
  rw [ginzburgTwoDifferential]
  exact liftDerivation_ofArrow_mul k _ _ (vertexIdempotent_mul_ginzburgTwoArrowRelator k)
    (ginzburgTwoArrowRelator_mul_vertexIdempotent k) e z

private theorem ginzburgTwoArrowRelator_mem_gradeBy_ginzburgTwoDegree {i j : Q}
    (e : GinzburgHom Q i j) :
    ginzburgTwoArrowRelator k e ∈
      gradeBy k ginzburgTwoDegree (ginzburgTwoDegree e + 1) := by
  cases e with
  | double a => simp [ginzburgTwoArrowRelator]
  | loop =>
      simpa [ginzburgTwoArrowRelator, ginzburgTwoDegree] using
        ginzburgMap_mem_gradeBy_ginzburgTwoDegree k (localPreprojectiveRelator k i)

/-- **The doubled path algebra consists of cycles**: the differential kills every doubled arrow,
hence every path in them. -/
@[simp]
theorem ginzburgTwoDifferential_ginzburgMap (x : pathAlgebra k (Symmetrify Q)) :
    ginzburgTwoDifferential k (ginzburgMap k x) = 0 := by
  have hpath : ∀ {a b : Symmetrify Q} (p : _root_.Quiver.Path a b),
      ginzburgTwoDifferential k
        (ofPath ⟨ginzburgOf.obj a, ginzburgOf.obj b, ginzburgOf.mapPath p⟩) = 0 := by
    intro a b p
    induction p with
    | nil =>
        rw [Prefunctor.mapPath_nil, ← vertexIdempotent_eq_ofPath,
          ginzburgTwoDifferential_vertexIdempotent]
    | cons p e ih =>
        rw [Prefunctor.mapPath_cons, ← ofArrow_mul_ofPath,
          ginzburgTwoDifferential_ofArrow_mul, ih, mul_zero, smul_zero, add_zero]
        exact mul_eq_zero_of_left (ginzburgTwoArrowRelator_double k e) _
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single y c =>
      obtain ⟨a, b, p⟩ := y
      rw [ginzburgMap, mapAlgHom_single, Prefunctor.mapTotalPath_mk,
        single_eq_smul_ofPath, map_smul, hpath, smul_zero]

private theorem ginzburgTwoDifferential_ginzburgTwoArrowRelator {i j : Q}
    (e : GinzburgHom Q i j) :
    ginzburgTwoDifferential k (ginzburgTwoArrowRelator k e) = 0 := by
  cases e with
  | double a => simp [ginzburgTwoArrowRelator]
  | loop => simp [ginzburgTwoArrowRelator]

/-- **The two-dimensional Ginzburg differential graded algebra** `Π₂(Q)`: the path algebra of the
Ginzburg quiver, graded by the cohomological degree, with the Ginzburg differential. -/
theorem isDGAlgebra_ginzburgTwoDifferential :
    IsDGAlgebra (gradeBy k ginzburgTwoDegree) (ginzburgTwoDifferential (Q := Q) k) := by
  rw [ginzburgTwoDifferential]
  exact isDGAlgebra_liftDerivation k _ _ (vertexIdempotent_mul_ginzburgTwoArrowRelator k)
    (ginzburgTwoArrowRelator_mul_vertexIdempotent k)
    (ginzburgTwoArrowRelator_mem_gradeBy_ginzburgTwoDegree k)
    (ginzburgTwoDifferential_ginzburgTwoArrowRelator k)

/-- **The square of the Ginzburg differential vanishes.** -/
@[simp]
theorem ginzburgTwoDifferential_sq_zero (x : pathAlgebra k (GinzburgQuiver Q)) :
    ginzburgTwoDifferential k (ginzburgTwoDifferential k x) = 0 :=
  (isDGAlgebra_ginzburgTwoDifferential k).sq_zero x

end Differential

end TauCeti
