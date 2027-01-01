/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The faces of a graph in the sphere, and the first homology of a plane curve, stated from Mathlib definitions only

This file states two theorems of this repository again, in one place and from Mathlib alone. It proves nothing; `AuditExtra/SolutionFaces.lean`
proves the two statements from `MilnorFibres.PlaneGraph.schoenflies_faces` and `MilnorFibres.PlaneCurveHomology.curve_homology`.
It was written after these two theorems, so it is not an independent formalization. Its use is that a reader needs no other file.

1. `Faces_of_graphs`. Section 7.2 of "Cluster parking complexes and Milnor fibres of reflection groups" takes from the theorem of Schoenflies:
"Each face F is an open disc, and there is a continuous map from the closed disc to the closure of F that is a homeomorphism from the interior
to F and maps the boundary circle to a closed walk ∂F in X." Here `X` is a connected finite graph embedded in the sphere `ℙ(E)`, `dim E = 2`.
2. `Homology_of_curve`. Examples 1.3 and 10.4 speak of "the surface of genus 21 with 8 punctures". It is a plane curve `P(x_0, x_1) = x_2^d` with
`d = 8` without its points on the line `x_2 = 0`. The genus of a smooth plane curve of degree `d` is `(d-1)(d-2)/2`, and `H_1` is free of twice this rank.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.ChallengeFaces
open scoped LinearAlgebra.Projectivization

/-! ## Finite graphs and their faces -/

/-- `X` is a finite graph in the space `T`, with the `v` vertices `a i` and the `e` edges `b j`. An edge is a path on `[-1, 1]`. Its inner points are
simple points that lie on no other edge and are not vertices; its two ends are vertices. Loops and multiple edges are allowed. -/
structure IsFiniteGraph {T : Type} [TopologicalSpace T] (X : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) : Prop where
  vertices_distinct : Function.Injective a
  edges_continuous : ∀ j, ContinuousOn (b j) (Set.Icc (-1) 1)
  inner_points_distinct : ∀ j, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ j', ∀ t' ∈ Set.Ioo (-1 : ℝ) 1, b j t = b j' t' → j = j' ∧ t = t'
  inner_points_not_vertices : ∀ i j, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, a i ≠ b j t
  ends_are_vertices : ∀ j, b j (-1) ∈ Set.range a ∧ b j 1 ∈ Set.range a
  union : X = Set.range a ∪ ⋃ j, b j '' Set.Icc (-1) 1

/-- `F` is a face of `X`: a connected component of the complement of `X`. -/
def IsFace {T : Type} [TopologicalSpace T] (X F : Set T) : Prop := ∃ p ∈ Xᶜ, F = connectedComponentIn Xᶜ p

/-- The map `f` on the closed unit disc takes the boundary circle to a closed walk: the circle is cut into finitely many arcs, and each arc runs once
through one edge, in one of the two directions, or stays at one vertex. (The second case is for a graph that is one point.) -/
def BoundaryIsClosedWalk {T : Type} {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) (f : ℂ → T) : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 2 * Real.pi ∧ ∀ k < n, t k < t (k + 1) ∧
    ((∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Set.Icc (t k) (t (k + 1))) ∧ Set.BijOn φ (Set.Icc (t k) (t (k + 1))) (Set.Icc (-1) 1) ∧
        ∀ s ∈ Set.Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = b j (φ s)) ∨
      ∃ i : Fin v, ∀ s ∈ Set.Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = a i)

/-- The printed property of a face. -/
def IsDiscWithClosedWalk {T : Type} [TopologicalSpace T] (F : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) : Prop :=
  ∃ f : ℂ → T, ContinuousOn f (Metric.closedBall 0 1) ∧ f '' Metric.closedBall 0 1 = closure F ∧ f '' Metric.ball 0 1 = F ∧
    Topology.IsEmbedding (fun z : Metric.ball (0 : ℂ) 1 => f z.1) ∧ BoundaryIsClosedWalk a b f

/-- **Each face of each connected finite graph in the sphere `ℙ(E)`, `dim E = 2`, is an open disc with a closed walk as boundary.** -/
def Faces_of_graphs : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E], Module.finrank ℂ E = 2 →
    ∀ (X : Set (ℙ ℂ E)) (v e : ℕ) (a : Fin v → ℙ ℂ E) (b : Fin e → ℝ → ℙ ℂ E), IsFiniteGraph X a b → IsConnected X →
      ∀ F, IsFace X F → IsDiscWithClosedWalk F a b

/-! ## The plane curve `P(x_0, x_1) = x_2^d` -/

/-- The points `[x_0 : x_1 : x_2]` of the complex projective plane with `P(x_0, x_1) = x_2^d`. -/
def planeCurve (d : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  {p | MvPolynomial.eval ![p.rep 0, p.rep 1] P = p.rep 2 ^ d}

/-- The first singular homology of `T` with coefficients in `k`. -/
abbrev H1 (k : Type) [CommRing k] (T : Type) [TopologicalSpace T] : ModuleCat.{0} k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj (TopCat.of T)

/-- **For a binary form `P` of degree `d ≥ 2` whose only critical point is `0`, the first homology of the curve `P(x_0, x_1) = x_2^d` is free of the
rank `(d-1)(d-2)`.** The coefficients are in any principal ideal domain of characteristic `0`, for example in `ℤ`. -/
def Homology_of_curve : Prop :=
  ∀ (k : Type) [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [CharZero k] (d : ℕ), 2 ≤ d →
    ∀ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous d → (∀ x : Fin 2 → ℂ, fderiv ℂ (fun z : Fin 2 → ℂ => MvPolynomial.eval z P) x = 0 ↔ x = 0) →
      Module.Free k (H1 k (planeCurve d P)) ∧ Module.finrank k (H1 k (planeCurve d P)) = (d - 1) * (d - 2)

end MilnorFibres.ChallengeFaces
