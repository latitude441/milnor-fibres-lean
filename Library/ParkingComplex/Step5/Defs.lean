/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step1.Defs
public import Library.ParkingComplex.Step1.Bridge

@[expose] public section

namespace F5

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Chains

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The sign-twisted cone with apex `c`: `(capCone c x) u = sign u c * x (u.erase c)` if `c ∈ u`, else `0`
(on a chain `x` avoiding `c`: `[t] ↦ ε(c, t) [t ∪ {c}]` with `ε(c, t) = sign (insert c t) c`). -/
def capCone (c : V) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun x u := if c ∈ u then sign u c * x (u.erase c) else 0
  map_add' a b := by
    funext u
    by_cases h : c ∈ u <;> simp [h, mul_add]
  map_smul' r a := by
    funext u
    by_cases h : c ∈ u <;> simp [h, mul_left_comm]

/-- The cap coordinate of `c`: `(capRestr c w) t = sign (insert c t) c * w (insert c t)` if `c ∉ t`, else `0`.
`capRestr c (capCone c x) = x` on chains avoiding `c`; the connecting map is `[z] ↦ ([capRestr c z])_c`. -/
def capRestr (c : V) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun w t := if c ∈ t then 0 else sign (insert c t) c * w (insert c t)
  map_add' a b := by
    funext t
    by_cases h : c ∈ t <;> simp [h, mul_add]
  map_smul' r a := by
    funext t
    by_cases h : c ∈ t <;> simp [h, mul_left_comm]

end Chains

section Interfaces

variable (V : Type) [LinearOrder V] [Fintype V]

structure ConeFacts : Prop where
  cone_bd : ∀ (c : V) (x : Finset V → ℤ), (∀ t : Finset V, c ∈ t → x t = 0) →
    gbd (capCone c x) = x - capCone c (gbd x)
  restr_gbd : ∀ (c : V) (w : Finset V → ℤ), capRestr c (gbd w) = -gbd (capRestr c w)
  cone_grade : ∀ (c : V) (n : ℤ) (x : Finset V → ℤ), x ∈ gradeC V n → capCone c x ∈ gradeC V (n + 1)
  restr_grade : ∀ (c : V) (n : ℤ) (w : Finset V → ℤ), w ∈ gradeC V (n + 1) → capRestr c w ∈ gradeC V n
  restr_cone : ∀ (c : V) (x : Finset V → ℤ), (∀ t : Finset V, c ∈ t → x t = 0) →
    capRestr c (capCone c x) = x

end Interfaces

end F5
