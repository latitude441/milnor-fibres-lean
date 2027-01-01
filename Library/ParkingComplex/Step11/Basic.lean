/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace F11

open F1

attribute [local instance high] Finset.decidableDforallFinset

section LV

variable {V : Type*} [LinearOrder V]

/-- `Δ` has lower vanishing: `H~_i(Δ; ℤ) = 0` for every `i < dim Δ`. -/
def LowerVanishing (Δ : Finset (Finset V)) : Prop :=
  ∀ i : ℤ, i < dim Δ → Subsingleton (homology Δ i)

/-- `K` (on `V`) and `L` (on `V'`) have the same dimension and isomorphic reduced homology over `ℤ`
in every degree. -/
def HomIso {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) : Prop :=
  dim K = dim L ∧ ∀ i : ℤ, Nonempty (homology K i ≃ₗ[ℤ] homology L i)

end LV

section Iso

variable {V : Type*} [LinearOrder V]

/-- The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`. (The vertex
type may contain elements that are not vertices.) -/
def verts (X : Finset (Finset V)) : Finset V :=
  (X.biUnion id).filter (fun v => ({v} : Finset V) ∈ X)

/-- `e` is a simplicial isomorphism from `X` (on `V`) to `Y` (on `W`): a bijection between the vertex
SETS `verts X` and `verts Y` such that every face of `X` is a set of vertices of `X`, every face of `Y`
is a set of vertices of `Y`, and a set `s` of vertices of `X` is a face of `X` if and only if its image
`e(s)` is a face of `Y` (so `e` maps the faces of `X` onto the faces of `Y`). -/
def IsSimpIsoMap {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) : Prop :=
  (∀ s ∈ X, s ⊆ verts X) ∧ (∀ t ∈ Y, t ⊆ verts Y) ∧
    ∀ s : Finset (verts X), s.map (Function.Embedding.subtype (· ∈ verts X)) ∈ X ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) ∈ Y

/-- `X ≅ Y`: there is a simplicial isomorphism from `X` to `Y` (the vertex types may differ). -/
def SimpIso {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) : Prop :=
  ∃ e : verts X ≃ verts Y, IsSimpIsoMap X Y e

/-- The image `e(s) ⊆ W` of a set `s ⊆ V` under a bijection `e : verts X ≃ verts Y` (the elements of
`s` that are not vertices of `X` are dropped; for a face `s` of `X` there are none). -/
def imageFace {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) (s : Finset V) : Finset W :=
  ((s.subtype (· ∈ verts X)).map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y))

end Iso

end F11
