/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Data.Finset.Sort

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialSet/StdSimplex.lean). -/

public section

open CategoryTheory Finset Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace SSet.stdSimplex

/-- A map of standard simplices `q : Δ[m] ⟶ Δ[n]` sends a simplex `x` of `Δ[m]` to the simplex
whose `j`-th vertex is the image of the `j`-th vertex of `x` under the vertex map of `q`. -/
lemma hom_app_apply {m n d : ℕ} (q : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (x : Δ[m] _⦋d⦌)
    (j : Fin (d + 1)) : q.app _ x j = yonedaEquiv q (x j) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply q]
  rfl

/-- The vertex map `asOrderHom x` of a simplex `x` of `Δ[n]` evaluates like `x` itself: both are
the vertex function of the morphism `objEquiv x : ⦋d⦌ ⟶ ⦋n⦌` of the simplex category. -/
@[simp]
lemma coe_asOrderHom {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) : ⇑(asOrderHom x) = ⇑x :=
  rfl

/-- The top simplex of `Δ[n]`, corresponding to its identity map, has `j` as its `j`-th vertex. -/
@[simp]
lemma yonedaEquiv_id_apply (n : ℕ) (j : Fin (n + 1)) : yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) j = j :=
  (rfl)

/-- The constant simplex at the vertex `k` of `Δ[n]` has all its vertices equal to `k`. -/
@[simp]
lemma const_apply (n : ℕ) (k : Fin (n + 1)) (d : ℕ) (t : Fin (d + 1)) :
    stdSimplex.const n k (op ⦋d⦌) t = k :=
  (rfl)

/-- The vertices of the image of a simplex `x` of `Δ[n]` under a simplicial operator `f` are the
vertices of `x` indexed through `f`. -/
@[simp]
lemma obj_map_apply {n d d' : ℕ} (f : op ⦋d⦌ ⟶ op ⦋d'⦌) (x : Δ[n] _⦋d⦌) (j : Fin (d' + 1)) :
    Δ[n].map f x j = x (f.unop.toOrderHom j) :=
  (rfl)

/-- The edge of `Δ[n]` from `a` to `b` starts at `a`. -/
@[simp]
lemma edge_apply_zero (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b) : edge n a b hab 0 = a :=
  (rfl)

/-- The edge of `Δ[n]` from `a` to `b` ends at `b`. -/
@[simp]
lemma edge_apply_one (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b) : edge n a b hab 1 = b :=
  (rfl)

/-- The vertex `j` of the composite of maps of standard simplices `F : Δ[d] ⟶ Δ[a]` and
`G : Δ[a] ⟶ Δ[k]` is the vertex of `G` at the vertex `j` of `F`. -/
@[simp]
lemma yonedaEquiv_comp_apply {d a k : ℕ} (F : Δ[d] ⟶ (Δ[a] : SSet.{u}))
    (G : Δ[a] ⟶ (Δ[k] : SSet.{u})) (j : Fin (d + 1)) :
    yonedaEquiv (F ≫ G) j = yonedaEquiv G (yonedaEquiv F j) := by
  rw [yonedaEquiv_comp, hom_app_apply]

/-- The vertex `j` of `stdSimplex.map g : Δ[d] ⟶ Δ[a]` is the image of `j` under `g`. -/
@[simp]
lemma yonedaEquiv_map_apply {d a : ℕ} (g : ⦋d⦌ ⟶ ⦋a⦌) (j : Fin (d + 1)) :
    yonedaEquiv.{u} (stdSimplex.map g) j = g.toOrderHom j := by
  rw [yonedaEquiv_map, objEquiv_symm_apply]

/-- The vertex `0` of an edge of `Δ[n]` from `y` to `x` is the vertex `y`, the face `δ 1` of the
edge. -/
lemma edge_edge_apply_zero {n : ℕ} {y x : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge y x) :
    e.edge 0 = y 0 :=
  (δ_apply e.edge 1 0).symm.trans (congrArg (fun s : Δ[n] _⦋0⦌ ↦ s 0) e.src_eq)

/-- The vertex `1` of an edge of `Δ[n]` from `y` to `x` is the vertex `x`, the face `δ 0` of the
edge. -/
lemma edge_edge_apply_one {n : ℕ} {y x : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge y x) :
    e.edge 1 = x 0 :=
  (δ_apply e.edge 0 0).symm.trans (congrArg (fun s : Δ[n] _⦋0⦌ ↦ s 0) e.tgt_eq)

/-- A standard simplex has at most one edge between any two vertices: an edge of `Δ[n]` is
determined by its endpoints. -/
instance subsingleton_edge {n : ℕ} (y x : (Δ[n] : SSet.{u}) _⦋0⦌) : Subsingleton (Edge y x) where
  allEq e e' := Edge.ext (stdSimplex.ext _ _ (Fin.forall_fin_two.2
    ⟨(edge_edge_apply_zero e).trans (edge_edge_apply_zero e').symm,
      (edge_edge_apply_one e).trans (edge_edge_apply_one e').symm⟩))

/-- Standard simplices are quasicategories, being isomorphic to nerves of linear orders. -/
instance quasicategory (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (isoNerve n).hom) h₀ hₙ
    exact ⟨σ ≫ (isoNerve n).inv, by rw [← Category.assoc, ← hσ]; simp⟩

/-- Standard simplices are connected: the edge from `0` to `k` joins every vertex `k` to the
initial vertex. -/
instance isConnected (n : ℕ) : (Δ[n] : SSet.{u}).IsConnected where
  allEq := π₀.rec fun x ↦ π₀.rec fun y ↦ by
    suffices h : ∀ k : Fin (n + 1), π₀.mk (obj₀Equiv.symm k) = π₀.mk (obj₀Equiv.symm 0) by
      rw [← obj₀Equiv.symm_apply_apply x, ← obj₀Equiv.symm_apply_apply y]
      exact (h _).trans (h _).symm
    intro k
    exact (π₀.sound (Edge.mk (x₀ := obj₀Equiv.symm 0) (x₁ := obj₀Equiv.symm k)
      (edge.{u} n 0 k (Fin.zero_le k)) (ext _ _ fun i ↦ by fin_cases i; rfl)
      (ext _ _ fun i ↦ by fin_cases i; rfl))).symm

end SSet.stdSimplex

namespace SSet

/-- The projection `K ⊗ Δ[0] ⟶ K` is an isomorphism, `Δ[0]` being terminal. -/
def fstStdSimplexZeroIso (K : SSet.{u}) : K ⊗ Δ[0] ≅ K where
  hom := fst K Δ[0]
  inv := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  hom_inv_id :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

@[simp]
lemma fstStdSimplexZeroIso_hom (K : SSet.{u}) : (fstStdSimplexZeroIso K).hom = fst K Δ[0] :=
  (rfl)

@[simp]
lemma fstStdSimplexZeroIso_inv (K : SSet.{u}) :
    (fstStdSimplexZeroIso K).inv = lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) :=
  (rfl)

/-- The projection `K ⊗ Δ[0] ⟶ K` is an isomorphism. -/
instance (K : SSet.{u}) : IsIso (fst K Δ[0]) :=
  (fstStdSimplexZeroIso K).isIso_hom

/-- The boundary `∂Δ[n + 2]` is connected: it contains every edge of `Δ[n + 2]`, in particular
the edge from `0` to each vertex. -/
instance boundary.isConnected (n : ℕ) : (∂Δ[n + 2] : SSet.{u}).IsConnected where
  nonempty := ⟨⟨stdSimplex.obj₀Equiv.symm 0, by simp [boundary_obj_eq_univ]⟩⟩
  allEq := π₀.rec fun x ↦ π₀.rec fun y ↦ by
    let v (k : Fin (n + 3)) : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm k, by simp [boundary_obj_eq_univ]⟩
    suffices h : ∀ k, π₀.mk (v k) = π₀.mk (v 0) by
      have hv (z : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌) : z = v (stdSimplex.obj₀Equiv z.1) :=
        Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
      rw [hv x, hv y]
      exact (h _).trans (h _).symm
    intro k
    exact (π₀.sound (Edge.mk (x₀ := v 0) (x₁ := v k)
      ⟨stdSimplex.edge.{u} _ 0 k (Fin.zero_le k), by simp [boundary_obj_eq_univ]⟩
      (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
      (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)))).symm

end SSet
