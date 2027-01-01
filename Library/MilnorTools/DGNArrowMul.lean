/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AcyclicOfFinrank

@[expose] public section

/-!
# The Ginzburg dg algebra of dimension N with potential 0

HAND PROOF. The double quiver has the arrows `a`, the opposite arrows `a*` and a loop `t_i` at each node, in degrees `0`, `2 - N` and `1 - N`. The differential
`d` is the graded derivation with `d a = d a* = 0` and `d t_i = ∑ a a* - ∑ a* a`, cut to the node `i`. (1) `rel_mem`: the relator has degree `2 - N`, by
induction over the sum (`rho_ind`). (2) `rel_sq`: `d` of each product of two arrows of the double quiver is `0`, so `d` of the relator is `0`, and `d d = 0` on
the generators. The signs play no part. A graded derivation whose square is `0` on the generators has square `0`. So `gamN` is a dg algebra. (3) `dat3`: for `N
= 3` the weights and the values of `d` on the generators are those of the three-dimensional algebra. A derivation is determined by its values on the generators,
so the two dg algebras are equal. The file then defines the category `D_N`, its simple objects, its stability conditions and the quotient by the braid group.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace DN

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver

variable {Q : Type} [Quiver.{0} Q]

/-- **the degrees for the dimension `N`**: the arrows `a` of `Q` in degree 0, the reversed arrows `a*` in degree `2 - N`, the loops `t_i` in degree `1 - N` -/
def degN (N : ℤ) : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ
  | _, _, .double (.inl _) => 0
  | _, _, .double (.inr _) => 2 - N
  | _, _, .loop _ => 1 - N

theorem degN_inl (N : ℤ) {i j : Q} (a : i ⟶ j) : degN N (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) = 0 := rfl

theorem degN_inr (N : ℤ) {i j : Q} (a : j ⟶ i) : degN N (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j) = 2 - N := rfl

theorem degN_loop (N : ℤ) (i : Q) : degN N (GinzburgHom.loop i) = 1 - N := rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem rel_l : ∀ {i j : Q} (e : GinzburgHom Q i j), (vertexIdempotent ℂ j : pathAlgebra ℂ (GinzburgQuiver Q)) * ginzburgTwoArrowRelator ℂ e = ginzburgTwoArrowRelator ℂ e
  | _, _, .double a => by rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.double a) = 0 from ginzburgTwoArrowRelator_double ℂ a, mul_zero]
  | _, _, .loop i => by
    have h := congrArg (ginzburgMap (Q := Q) ℂ) (doubledVertexIdempotent_mul_localPreprojectiveRelator (Q := Q) ℂ i)
    rw [map_mul, ginzburgMap_doubledVertexIdempotent (Q := Q)] at h
    rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.loop i) = _ from ginzburgTwoArrowRelator_loop ℂ i]; exact h

theorem rel_r : ∀ {i j : Q} (e : GinzburgHom Q i j), ginzburgTwoArrowRelator ℂ e * (vertexIdempotent ℂ i : pathAlgebra ℂ (GinzburgQuiver Q)) = ginzburgTwoArrowRelator ℂ e
  | _, _, .double a => by rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.double a) = 0 from ginzburgTwoArrowRelator_double ℂ a, zero_mul]
  | _, _, .loop i => by
    have h := congrArg (ginzburgMap (Q := Q) ℂ) (localPreprojectiveRelator_mul_doubledVertexIdempotent (Q := Q) ℂ i)
    rw [map_mul, ginzburgMap_doubledVertexIdempotent (Q := Q)] at h
    rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.loop i) = _ from ginzburgTwoArrowRelator_loop ℂ i]; exact h

variable (Q) in
/-- **the differential for the dimension `N`**: the graded derivation of degree +1 with `d a = 0`, `d a* = 0`, `d t_i = ∑ a a* - ∑ a* a`; `N` enters only in the sign `(-1)^|x|` of the rule `d(x y) = dx y + (-1)^|x| x dy` -/
noncomputable def dGN (N : ℤ) : pathAlgebra ℂ (GinzburgQuiver Q) →ₗ[ℂ] pathAlgebra ℂ (GinzburgQuiver Q) := liftDerivation ℂ (degN N) (ginzburgTwoArrowRelator ℂ)

theorem dGN_e (N : ℤ) (v : GinzburgQuiver Q) : dGN Q N (vertexIdempotent ℂ v) = 0 := by rw [dGN, liftDerivation_vertexIdempotent]

theorem dGN_arrow (N : ℤ) {i j : GinzburgQuiver Q} (e : i ⟶ j) : dGN Q N (ofArrow e) = ginzburgTwoArrowRelator ℂ e := liftDerivation_ofArrow ℂ _ _ (rel_r (Q := Q)) e

theorem dGN_arrow_mul (N : ℤ) {i j : GinzburgQuiver Q} (e : i ⟶ j) (z : pathAlgebra ℂ (GinzburgQuiver Q)) :
    dGN Q N (ofArrow e * z) = ginzburgTwoArrowRelator ℂ e * z + (degN N e).negOnePow • (ofArrow e * dGN Q N z) := liftDerivation_ofArrow_mul ℂ _ _ (rel_l (Q := Q)) (rel_r (Q := Q)) e z

theorem dGN_double (N : ℤ) {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : dGN Q N (ofArrow (GinzburgHom.double a)) = 0 := (dGN_arrow N _).trans (ginzburgTwoArrowRelator_double ℂ a)

theorem dGN_loop (N : ℤ) (i : Q) : dGN Q N (ofArrow (GinzburgHom.loop i)) = ginzburgMap ℂ (localPreprojectiveRelator ℂ i) := (dGN_arrow N _).trans (ginzburgTwoArrowRelator_loop ℂ i)

/-- `ρ_i = ∑ a a* - ∑ a* a` as a combination of products of two double arrows -/
theorem rho_ind {p : pathAlgebra ℂ (GinzburgQuiver Q) → Prop} (hs : ∀ x y, p x → p y → p (x - y)) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (h1 : ∀ {i j : Q} (a : i ⟶ j), p (ofArrow (GinzburgHom.double (.inl a) : GinzburgHom Q i j) * ofArrow (GinzburgHom.double (.inr a) : GinzburgHom Q j i)))
    (h2 : ∀ {i j : Q} (a : i ⟶ j), p (ofArrow (GinzburgHom.double (.inr a) : GinzburgHom Q j i) * ofArrow (GinzburgHom.double (.inl a) : GinzburgHom Q i j))) (i : Q) :
    p (ginzburgMap ℂ (localPreprojectiveRelator ℂ i)) := by
  rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum]
  refine hs _ _ (Finset.sum_induction _ p ha h0 fun k _ => ?_) (Finset.sum_induction _ p ha h0 fun k _ => ?_)
  · rw [map_sum]
    refine Finset.sum_induction _ p ha h0 fun a _ => ?_
    rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]; exact h1 a
  · rw [map_sum]
    refine Finset.sum_induction _ p ha h0 fun a _ => ?_
    rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]; exact h2 a

theorem rel_mem (N : ℤ) : ∀ {i j : Q} (e : GinzburgHom Q i j), ginzburgTwoArrowRelator ℂ e ∈ gradeBy ℂ (degN (Q := Q) N) (degN (Q := Q) N e + 1)
  | _, _, .double a => by rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.double a) = 0 from ginzburgTwoArrowRelator_double ℂ a]; exact Submodule.zero_mem _
  | _, _, .loop i => by
    rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.loop i) = _ from ginzburgTwoArrowRelator_loop ℂ i, show degN N (GinzburgHom.loop i) + 1 = 2 - N by rw [degN_loop]; ring]
    refine rho_ind (p := fun x => x ∈ gradeBy ℂ (degN (Q := Q) N) (2 - N)) (fun _ _ => Submodule.sub_mem _) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun a => ?_) (fun a => ?_) i
    · have := gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul (ofArrow_mem_gradeBy (k := ℂ) (degN (Q := Q) N) (GinzburgHom.double (.inl a))) (ofArrow_mem_gradeBy (k := ℂ) (degN (Q := Q) N) (GinzburgHom.double (.inr a))))
      rwa [degN_inl, degN_inr, zero_add] at this
    · have := gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul (ofArrow_mem_gradeBy (k := ℂ) (degN (Q := Q) N) (GinzburgHom.double (.inr a))) (ofArrow_mem_gradeBy (k := ℂ) (degN (Q := Q) N) (GinzburgHom.double (.inl a))))
      rwa [degN_inl, degN_inr, add_zero] at this

/-- `d d = 0` on the arrows, for each `N`: `d(a a*) = da a* + a da* = 0`, `d(a* a) = da* a ± a* da = 0`; the sign plays no part because `d a = d a* = 0` -/
theorem rel_sq (N : ℤ) : ∀ {i j : Q} (e : GinzburgHom Q i j), dGN Q N (ginzburgTwoArrowRelator ℂ e) = 0
  | _, _, .double a => by rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.double a) = 0 from ginzburgTwoArrowRelator_double ℂ a, map_zero]
  | _, _, .loop i => by
    rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.loop i) = _ from ginzburgTwoArrowRelator_loop ℂ i]
    have key {i j k : Q} (a : (j ⟶ k) ⊕ (k ⟶ j)) (b : (i ⟶ j) ⊕ (j ⟶ i)) : dGN Q N (ofArrow (GinzburgHom.double a) * ofArrow (GinzburgHom.double b)) = 0 := by
      refine (dGN_arrow_mul N _ _).trans ?_
      rw [show ginzburgTwoArrowRelator ℂ (GinzburgHom.double a) = 0 from ginzburgTwoArrowRelator_double ℂ a, dGN_double, zero_mul, mul_zero, smul_zero, add_zero]
    exact rho_ind (p := fun x => dGN Q N x = 0) (fun x y hx hy => by rw [map_sub, hx, hy, sub_zero]) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) (fun a => key _ _) (fun a => key _ _) i

variable (Q) in
/-- **the Ginzburg dg algebra of dimension `N`** of `Q` with the potential 0, over `ℂ` -/
theorem gamN (N : ℤ) : IsDGAlgebra (gradeBy ℂ (degN (Q := Q) N)) (dGN Q N) :=
  isDGAlgebra_liftDerivation ℂ _ _ (rel_l (Q := Q)) (rel_r (Q := Q)) (rel_mem (Q := Q) N) (rel_sq (Q := Q) N)

variable (Q) in
abbrev DQN (N : ℤ) : Type 1 := D (gamN Q N)

/-- `S` is the simple object at the node `i`; word for word `VIII10C.DG.IsSimpleAt` -/
def IsSimpleAtN (N : ℤ) (i : Q) (S : DQN Q N) : Prop :=
  ∃ x ∈ S.obj.obj.grading 0, S.obj.obj.differential x = 0 ∧ (∀ y, S.obj.obj.differential y ≠ x) ∧ (∀ z, S.obj.obj.differential z = 0 → ∃ (c : ℂ) (y : S.obj.obj), z = c • x + S.obj.obj.differential y) ∧
    ∃ y, MulOpposite.op (vertexIdempotent ℂ (show GinzburgQuiver Q from i)) • x = x + S.obj.obj.differential y

variable (Q) in
/-- the stability conditions of `D_N` -/
abbrev StabN (N : ℤ) : Type 1 := VIII10C.CatStab.Cond (DQN Q N)

variable (Q) in
/-- `Stab(D_N)/Br(D_N)` -/
abbrev StabBrN (N : ℤ) : Type 1 := VIII10C.CatStab.Quo (C := DQN Q N) fun S => ∃ i : Q, IsSimpleAtN N i S

theorem deg3 : ∀ {i j : GinzburgQuiver Q} (e : i ⟶ j), degN 3 e = ginzburgThreeDegree e
  | _, _, .double (.inl a) => (ginzburgThreeDegree_double_inl a).symm
  | _, _, .double (.inr a) => (ginzburgThreeDegree_double_inr a).symm
  | _, _, .loop i => (ginzburgThreeDegree_loop i).symm

theorem d3_arrow : ∀ {i j : Q} (e : GinzburgHom Q i j), ginzburgThreeDifferential ℂ 0 (ofArrow (Q := GinzburgQuiver Q) e) = ginzburgTwoArrowRelator ℂ e
  | _, _, .double (.inl a) => (ginzburgThreeDifferential_ofArrow_original ℂ 0 a).trans (ginzburgTwoArrowRelator_double ℂ _).symm
  | _, _, .double (.inr a) => ((ginzburgThreeDifferential_ofArrow_reverse ℂ 0 a).trans (by simp)).trans (ginzburgTwoArrowRelator_double ℂ _).symm
  | _, _, .loop i => (ginzburgThreeDifferential_ofArrow_loop ℂ 0 i).trans (ginzburgTwoArrowRelator_loop ℂ i).symm

variable (Q) in
/-- a path algebra of the Ginzburg quiver with a weight and a differential that make it a dg algebra -/
structure Dat where
  wt : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ
  d : pathAlgebra ℂ (GinzburgQuiver Q) →ₗ[ℂ] pathAlgebra ℂ (GinzburgQuiver Q)
  h : IsDGAlgebra (gradeBy ℂ @wt) d

variable (Q) in
/-- **for `N = 3` the dg algebra is the one of `VIII10C`**: the weights, the differentials and the proofs are equal. So each statement about `gamN Q 3` is the statement about `gam Q`. -/
theorem dat3 : (⟨degN 3, dGN Q 3, gamN Q 3⟩ : Dat Q) = ⟨ginzburgThreeDegree, ginzburgThreeDifferential ℂ 0, gam Q⟩ := by
  have h1 : @degN Q _ 3 = @ginzburgThreeDegree Q _ := by funext i j e; exact deg3 e
  have h2 : dGN Q 3 = ginzburgThreeDifferential ℂ 0 := by
    refine (liftDerivation_unique ℂ (degN 3) _ (rel_l (Q := Q)) (rel_r (Q := Q)) (ginzburgThreeDifferential ℂ 0) (ginzburgThreeDifferential_vertexIdempotent ℂ 0) ?_ ?_).symm
    · rw [h1]; exact fun hx y => ginzburgThreeDifferential_mul ℂ 0 hx y
    · exact fun e => d3_arrow e
  have h3 : ∀ (w w' : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ) (d d' : pathAlgebra ℂ (GinzburgQuiver Q) →ₗ[ℂ] pathAlgebra ℂ (GinzburgQuiver Q)) (h : IsDGAlgebra (gradeBy ℂ @w) d) (h' : IsDGAlgebra (gradeBy ℂ @w') d'),
      @w = @w' → d = d' → (⟨@w, d, h⟩ : Dat Q) = ⟨@w', d', h'⟩ := by
    rintro w w' d d' h h' e rfl
    subst e; rfl
  exact h3 _ _ _ _ _ _ h1 h2

/-- the text of `IsSimpleAt` for any such dg algebra -/
def Dat.simp (t : Dat Q) (i : Q) (S : D t.h) : Prop :=
  ∃ x ∈ S.obj.obj.grading 0, S.obj.obj.differential x = 0 ∧ (∀ y, S.obj.obj.differential y ≠ x) ∧ (∀ z, S.obj.obj.differential z = 0 → ∃ (c : ℂ) (y : S.obj.obj), z = c • x + S.obj.obj.differential y) ∧
    ∃ y, MulOpposite.op (vertexIdempotent ℂ (show GinzburgQuiver Q from i)) • x = x + S.obj.obj.differential y

end Quiver

end DN

end
