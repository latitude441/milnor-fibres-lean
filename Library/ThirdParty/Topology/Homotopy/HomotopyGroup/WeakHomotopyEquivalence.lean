/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Compat437
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.LoopSpace

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean). -/

public section

open scoped Topology Topology.Homotopy ContinuousMap

open Topology.Homotopy

namespace HomotopyGroup

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty N] {x : X} {y : Y}

/-- **Surjectivity in degree zero through path components.** For an empty type `N` of cube
directions, `π_N(Y, y)` is the set of path components of `Y`, so the map induced by `f` is
surjective when every point of `Y` is joined to a point of the image of `f`. -/
theorem map_surjective_of_isEmpty_of_exists_joined (f : C(X, Y)) (hf : f x = y)
    (h : ∀ b, ∃ a, Joined (f a) b) : Function.Surjective (map (N := N) f hf) := by
  intro c
  induction c using Quotient.inductionOn with | h γ => ?_
  obtain ⟨a, ha⟩ := h (γ 0)
  refine ⟨⟦(genLoopHomeoOfIsEmpty N x).symm a⟧,
    (homotopyGroupEquivZerothHomotopyOfIsEmpty N y).injective ?_⟩
  rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk,
    homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, genLoopHomeoOfIsEmpty_symm_apply]
  exact ZerothHomotopy.sound ha.somePath

end HomotopyGroup

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {g : C(Y, Z)}

/-- If `f : C(X, Y)` induces an injection on the zeroth homotopy set `π_N(X, a)` (for an empty
cube-direction type `N` such as `Fin 0`), then `f a` and `f b` lie in the same path component of `Y`
if and only if `a` and `b` lie in the same path component of `X`. -/
theorem joined_iff_of_injective_homotopyGroupMap {N : Type*} [IsEmpty N] (f : C(X, Y)) {a b : X}
    (h : Function.Injective (HomotopyGroup.map (N := N) f (rfl : f a = f a))) :
    Joined (f a) (f b) ↔ Joined a b := by
  refine ⟨fun hab_join ↦ ?_, fun hab_join ↦ hab_join.map f.continuous⟩
  let φX := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := X) N a
  let φY := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := Y) N (f a)
  let pt (c : X) : HomotopyGroup N X a := ⟦(genLoopHomeoOfIsEmpty N a).symm c⟧
  have hφX (c : X) : φX (pt c) = ZerothHomotopy.mk c := by
    rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, genLoopHomeoOfIsEmpty_symm_apply]
  have hmap (c : X) : φY (HomotopyGroup.map f rfl (pt c)) = ZerothHomotopy.mk (f c) := by
    rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk, genLoopHomeoOfIsEmpty_symm_apply]
  have hab : HomotopyGroup.map f rfl (pt a) = HomotopyGroup.map f rfl (pt b) :=
    φY.injective <| by rw [hmap, hmap]; exact ZerothHomotopy.sound hab_join.somePath
  have := congrArg φX (h hab)
  rw [hφX, hφX] at this
  exact Quotient.exact this

/-- A continuous map `f : X → Y` is a **weak homotopy equivalence** if every point of `Y` is
joined by a path to a point of the image of `f`, and `f` induces a bijection
`π_n(X, x) → π_n(Y, f x)` for every `n` and every `x : X`.
Since `π_0(X, x)` is the set of path components of `X`, the condition in degree `0` says that `f`
is injective on path components, and also surjective on them as soon as `X` is nonempty. The
field `exists_joined`, surjectivity on path components, adds to this only when `X` is empty: it
then forces `Y` to be empty as well. -/
structure IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop where
  /-- Every point of the target is joined by a path to a point of the image. -/
  exists_joined (y : Y) : ∃ x, Joined (f x) y
  /-- The induced map `π_n(X, x) → π_n(Y, f x)` is bijective for every `n` and every `x`. -/
  bijective (n : ℕ) (x : X) :
    Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x))

namespace IsWeakHomotopyEquivalence

/-- A weak homotopy equivalence induces a bijection on the homotopy groups indexed by any finite
type of cube directions, not only on the groups `π_n` indexed by `Fin n`. -/
theorem map_bijective (hf : f.IsWeakHomotopyEquivalence) (N : Type*) [Finite N] (x : X) :
    Function.Bijective (HomotopyGroup.map (N := N) f (rfl : f x = f x)) :=
  (HomotopyGroup.bijective_map_iff_of_equiv f rfl (Finite.equivFin N)).2 (hf.bijective _ x)

/-- A weak homotopy equivalence is injective on path components: two points of `X` are joined by
a path exactly when their images are. -/
@[simp]
theorem joined_iff (hf : f.IsWeakHomotopyEquivalence) {a b : X} :
    Joined (f a) (f b) ↔ Joined a b :=
  f.joined_iff_of_injective_homotopyGroupMap (hf.bijective 0 a).injective

/-- A map homotopic to a weak homotopy equivalence is a weak homotopy equivalence. -/
theorem of_homotopic {f₀ f₁ : C(X, Y)} (hf : f₀.IsWeakHomotopyEquivalence) (h : f₀.Homotopic f₁) :
    f₁.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x, hx⟩ := hf.exists_joined y
    exact ⟨x, (Joined.symm ⟨h.some.evalAt x⟩).trans hx⟩
  bijective n x := by
    rw [HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy h.some]
    exact (Equiv.bijective _).comp (hf.bijective n x)

/-- The identity map is a weak homotopy equivalence. -/
protected theorem id : (ContinuousMap.id X).IsWeakHomotopyEquivalence where
  exists_joined y := ⟨y, Joined.refl y⟩
  bijective _ _ := Function.bijective_iff_has_inverse.2
    ⟨id, HomotopyGroup.map_id_apply, HomotopyGroup.map_id_apply⟩

/-- A composite of weak homotopy equivalences is a weak homotopy equivalence. -/
theorem comp (hg : g.IsWeakHomotopyEquivalence) (hf : f.IsWeakHomotopyEquivalence) :
    (g.comp f).IsWeakHomotopyEquivalence where
  exists_joined z := by
    obtain ⟨y, hy⟩ := hg.exists_joined z
    obtain ⟨x, hx⟩ := hf.exists_joined y
    exact ⟨x, (hx.map g.continuous).trans hy⟩
  bijective n x :=
    HomotopyGroup.map_comp_map g rfl f rfl ▸ (hg.bijective n (f x)).comp (hf.bijective n x)

/-- **Two out of three, left cancellation.** If `g` and `g ∘ f` are weak homotopy equivalences,
then so is `f`. -/
theorem of_postcomp (hg : g.IsWeakHomotopyEquivalence)
    (hgf : (g.comp f).IsWeakHomotopyEquivalence) : f.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x, hx⟩ := hgf.exists_joined (g y)
    exact ⟨x, hg.joined_iff.1 hx⟩
  bijective n x := (Function.Bijective.of_comp_iff' (hg.bijective n (f x)) _).1
    (HomotopyGroup.map_comp_map g rfl f rfl ▸ hgf.bijective n x)

/-- **Two out of three, right cancellation.** If `f` and `g ∘ f` are weak homotopy equivalences,
then so is `g`. At a point `y` of `Y`, the induced map on homotopy groups is compared, by
base-point change along a path from a point `f x` to `y` and along its image under `g`, with the
induced map at `f x`, which is bijective by cancellation on the right. -/
theorem of_precomp (hf : f.IsWeakHomotopyEquivalence)
    (hgf : (g.comp f).IsWeakHomotopyEquivalence) : g.IsWeakHomotopyEquivalence where
  exists_joined z := by
    obtain ⟨x, hx⟩ := hgf.exists_joined z
    exact ⟨f x, hx⟩
  bijective n y := by
    obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
    exact (g.bijective_map_iff_of_path γ).1
      ((Function.Bijective.of_comp_iff _ (hf.bijective n x)).1
        (HomotopyGroup.map_comp_map g rfl f rfl ▸ hgf.bijective n x))

section Square

variable {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] {g : C(X', Y')}
  {i : C(X, X')} {j : C(Y, Y')}

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, every point
of `Y'` is joined to a point of the image of `j` exactly when every point of `X'` is joined to a
point of the image of `i`. -/
theorem forall_exists_joined_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) :
    (∀ y', ∃ y, Joined (j y) y') ↔ ∀ x', ∃ x, Joined (i x) x' := by
  have hgi (x : X) : g (i x) = j (f x) := DFunLike.congr_fun hi x
  refine ⟨fun h x' ↦ ?_, fun h y' ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (g x')
    obtain ⟨x, hx⟩ := hf.exists_joined y
    refine ⟨x, hg.joined_iff.1 ?_⟩
    rw [hgi]
    exact (hx.map j.continuous).trans hy
  · obtain ⟨x', hx'⟩ := hg.exists_joined y'
    obtain ⟨x, hx⟩ := h x'
    refine ⟨f x, ?_⟩
    rw [← hgi]
    exact (hx.map g.continuous).trans hx'

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, the map
`π_N(Y, f x) → π_N(Y', j (f x))` induced by `j` is surjective exactly when the map
`π_N(X, x) → π_N(X', i x)` induced by `i` is. -/
theorem surjective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N]
    (x : X) :
    Function.Surjective (HomotopyGroup.map (N := N) j (rfl : j (f x) = j (f x))) ↔
      Function.Surjective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  have hjx : j (f x) = g (i x) := (DFunLike.congr_fun hi x).symm
  have hsq : HomotopyGroup.map (N := N) g rfl ∘ HomotopyGroup.map i rfl =
      HomotopyGroup.map j hjx ∘ HomotopyGroup.map f (rfl : f x = f x) := by
    rw [HomotopyGroup.map_comp_map_of_comp_eq hi rfl rfl hjx,
      HomotopyGroup.map_comp_map_of_comp_eq rfl hjx rfl hjx]
  rw [← HomotopyGroup.surjective_map_congr (rfl : j = j) hjx rfl,
    ← Function.Surjective.of_comp_iff _ (hf.map_bijective N x).surjective, ← hsq,
    Function.Surjective.of_comp_iff' (hg.map_bijective N (i x))]

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, the map
`π_N(Y, f x) → π_N(Y', j (f x))` induced by `j` is injective exactly when the map
`π_N(X, x) → π_N(X', i x)` induced by `i` is. -/
theorem injective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N]
    (x : X) :
    Function.Injective (HomotopyGroup.map (N := N) j (rfl : j (f x) = j (f x))) ↔
      Function.Injective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  have hjx : j (f x) = g (i x) := (DFunLike.congr_fun hi x).symm
  have hsq : HomotopyGroup.map (N := N) g rfl ∘ HomotopyGroup.map i rfl =
      HomotopyGroup.map j hjx ∘ HomotopyGroup.map f (rfl : f x = f x) := by
    rw [HomotopyGroup.map_comp_map_of_comp_eq hi rfl rfl hjx,
      HomotopyGroup.map_comp_map_of_comp_eq rfl hjx rfl hjx]
  rw [← HomotopyGroup.injective_map_congr (rfl : j = j) hjx rfl,
    ← Function.Injective.of_comp_iff' _ (hf.map_bijective N x), ← hsq,
    Function.Injective.of_comp_iff (hg.map_bijective N (i x)).injective]

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, `j` induces
surjections `π_N(Y, y) → π_N(Y', j y)` at every point `y` exactly when `i` induces surjections
`π_N(X, x) → π_N(X', i x)` at every point `x`. -/
theorem forall_surjective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N] :
    (∀ y, Function.Surjective (HomotopyGroup.map (N := N) j (rfl : j y = j y))) ↔
      ∀ x, Function.Surjective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  refine ⟨fun h x ↦ (hf.surjective_map_iff_of_comp_eq hg hi N x).1 (h (f x)), fun h y ↦ ?_⟩
  obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
  exact (j.surjective_map_iff_of_path γ).1
    ((hf.surjective_map_iff_of_comp_eq hg hi N x).2 (h x))

/-- In a square `g ∘ i = j ∘ f` whose maps `f` and `g` are weak homotopy equivalences, `j` induces
injections `π_N(Y, y) → π_N(Y', j y)` at every point `y` exactly when `i` induces injections
`π_N(X, x) → π_N(X', i x)` at every point `x`. -/
theorem forall_injective_map_iff_of_comp_eq (hf : f.IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) (hi : g.comp i = j.comp f) (N : Type*) [Finite N] :
    (∀ y, Function.Injective (HomotopyGroup.map (N := N) j (rfl : j y = j y))) ↔
      ∀ x, Function.Injective (HomotopyGroup.map (N := N) i (rfl : i x = i x)) := by
  refine ⟨fun h x ↦ (hf.injective_map_iff_of_comp_eq hg hi N x).1 (h (f x)), fun h y ↦ ?_⟩
  obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
  exact (j.injective_map_iff_of_path γ).1
    ((hf.injective_map_iff_of_comp_eq hg hi N x).2 (h x))

end Square

end IsWeakHomotopyEquivalence

/-- **A homotopy equivalence is a weak homotopy equivalence.** -/
theorem HomotopyEquiv.isWeakHomotopyEquivalence (e : X ≃ₕ Y) :
    e.toFun.IsWeakHomotopyEquivalence where
  exists_joined y := ⟨e.invFun y, ⟨e.right_inv.some.evalAt y⟩⟩
  bijective _ x := HomotopyGroup.map_bijective_of_homotopyEquiv e x

end ContinuousMap
