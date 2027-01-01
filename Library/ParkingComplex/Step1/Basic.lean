/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs

@[expose] public section

namespace F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- `Δ` is a finite abstract simplicial complex on `V`: it contains the empty face and every subset of
a face is a face. (The void complex, with no faces at all, is excluded.) -/
def IsComplex (Δ : Finset (Finset V)) : Prop :=
  ∅ ∈ Δ ∧ ∀ s ∈ Δ, ∀ t, t ⊆ s → t ∈ Δ

/-- The dimension: one less than the largest number of vertices of a face; `dim {∅} = -1`. -/
def dim (Δ : Finset (Finset V)) : ℤ :=
  ((Δ.sup Finset.card : ℕ) : ℤ) - 1

/-- The facets: the faces contained in no other face. -/
def facets (Δ : Finset (Finset V)) : Finset (Finset V) :=
  Δ.filter (fun s => ∀ t ∈ Δ, s ⊆ t → s = t)

/-- `Δ` is pure: every facet has dimension `dim Δ`. -/
def IsPure (Δ : Finset (Finset V)) : Prop :=
  ∀ s ∈ facets Δ, (s.card : ℤ) - 1 = dim Δ

/-- The induced (full) subcomplex `Δ[A] = {s ∈ Δ : s ⊆ A}`. -/
def induced (Δ : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  Δ.filter (fun s => s ⊆ A)

/-- The link `lk_Δ(s) = {t : t ∩ s = ∅, t ∪ s ∈ Δ}`. -/
def link (Δ : Finset (Finset V)) (s : Finset V) : Finset (Finset V) :=
  Δ.filter (fun t => Disjoint t s ∧ t ∪ s ∈ Δ)

/-- The faces of dimension `n` (with `n + 1` vertices). `faces Δ (-1) = {∅}` for a complex. -/
def faces (Δ : Finset (Finset V)) (n : ℤ) : Finset (Finset V) :=
  Δ.filter (fun s => (s.card : ℤ) = n + 1)

/-- The chain group `C~_n(Δ; ℤ)`: integer coefficients on the `n`-faces (free with basis the faces). -/
abbrev Chains (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  (faces Δ n) → ℤ

/-- The orientation sign of `v` in `s`: `(-1)^j` where `j` is the position of `v` in `s` listed in
increasing order (counted from `0`), i.e. the number of elements of `s` below `v`. -/
def sign (s : Finset V) (v : V) : ℤ :=
  (-1) ^ (s.filter (fun u => u < v)).card

/-- The boundary matrix from dimension `m` to dimension `n` (used with `m = n + 1`): the entry at
`(t, s)` is the coefficient of `[t]` in `∂[s] = ∑_{v ∈ s} sign s v · [s \ {v}]`. -/
def bdMatrix (Δ : Finset (Finset V)) (m n : ℤ) : Matrix (faces Δ n) (faces Δ m) ℤ :=
  fun t s => ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = (t : Finset V) then sign s v else 0

/-- The boundary map `C~_m(Δ; ℤ) → C~_n(Δ; ℤ)` (used with `m = n + 1`). -/
def bd (Δ : Finset (Finset V)) (m n : ℤ) : Chains Δ m →ₗ[ℤ] Chains Δ n :=
  (bdMatrix Δ m n).mulVecLin

/-- Reduced simplicial homology `H~_n(Δ; ℤ)`: the `n`-cycles modulo the `n`-boundaries (written as
cycles modulo (boundaries ∩ cycles), which is the same for a complex). -/
abbrev homology (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (bd Δ n (n - 1)) ⧸
    (LinearMap.range (bd Δ (n + 1) n)).comap (LinearMap.ker (bd Δ n (n - 1))).subtype

/-- The cochain group `C~^n(Δ; ℤ) = Hom_ℤ(C~_n(Δ; ℤ), ℤ)`. -/
abbrev Cochains (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  Module.Dual ℤ (Chains Δ n)

/-- The coboundary `C~^n → C~^m` (used with `m = n + 1`): the transpose `φ ↦ φ ∘ ∂` of the boundary
`C~_m → C~_n`. -/
def cobd (Δ : Finset (Finset V)) (n m : ℤ) : Cochains Δ n →ₗ[ℤ] Cochains Δ m :=
  (bd Δ m n).dualMap

/-- Reduced simplicial cohomology `H~^n(Δ; ℤ)`: the `n`-cocycles modulo the `n`-coboundaries. -/
abbrev cohomology (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (cobd Δ n (n + 1)) ⧸
    (LinearMap.range (cobd Δ (n - 1) n)).comap (LinearMap.ker (cobd Δ n (n + 1))).subtype

/-- Cohen–Macaulay over `ℤ` (Reisner's condition with integer coefficients): `Δ` is a complex and for
every face `s` of `Δ`, the empty face included, `H~_i(lk s; ℤ) = 0` for every `i < dim lk s`. -/
def IsCM (Δ : Finset (Finset V)) : Prop :=
  IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i : ℤ, i < dim (link Δ s) → Subsingleton (homology (link Δ s) i)

/-- `Δ` is a `ℤ`-homology `d`-sphere: `Δ` is a complex and for every face `s`, the empty face included,
`H~_i(lk s; ℤ) ≅ ℤ` for `i = d - |s|` and `H~_i(lk s; ℤ) = 0` for every other `i`. -/
def IsHomologySphere (Δ : Finset (Finset V)) (d : ℤ) : Prop :=
  IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i : ℤ,
    (i = d - (s.card : ℤ) → Nonempty (homology (link Δ s) i ≃ₗ[ℤ] ℤ)) ∧
    (i ≠ d - (s.card : ℤ) → Subsingleton (homology (link Δ s) i))

end F1
