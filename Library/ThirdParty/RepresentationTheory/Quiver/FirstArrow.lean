/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
public import Library.ThirdParty.Combinatorics.Quiver.TotalPath

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/RepresentationTheory/Quiver/FirstArrow.lean). -/

public section

namespace TauCeti

universe u v

variable {V : Type u} [Quiver.{v} V]

/-- The forward map of the first-arrow decomposition, by recursion on the path: a path
`p.cons e` whose initial segment `p` is trivial has `e` for its first arrow and nothing left over,
and otherwise it has the first arrow of `p`, followed by the tail of `p` extended by `e`. -/
private def pathFirstArrowSplit {a : V} : ∀ {j : V}, Quiver.Path a j →
    (PLift (a = j) ⊕ Σ b : V, (a ⟶ b) × Quiver.Path b j)
  | _, .nil => Sum.inl ⟨rfl⟩
  | j, .cons p e =>
      match pathFirstArrowSplit p with
      | Sum.inl h => Sum.inr ⟨j, e.cast h.down.symm rfl, Quiver.Path.nil⟩
      | Sum.inr ⟨b, f, q⟩ => Sum.inr ⟨b, f, q.cons e⟩

/-- The inverse map of the first-arrow decomposition: the trivial path on the left summand, and the
first arrow prepended to the remaining path on the right. -/
private def pathOfFirstArrow {a j : V} :
    (PLift (a = j) ⊕ Σ b : V, (a ⟶ b) × Quiver.Path b j) → Quiver.Path a j
  | Sum.inl ⟨rfl⟩ => Quiver.Path.nil
  | Sum.inr ⟨_, e, p⟩ => e.toPath.comp p

private theorem pathFirstArrowSplit_cons {a c j : V} (p : Quiver.Path a c) (e : c ⟶ j) :
    pathFirstArrowSplit (p.cons e) =
      (match pathFirstArrowSplit p with
        | Sum.inl h => Sum.inr ⟨j, e.cast h.down.symm rfl, Quiver.Path.nil⟩
        | Sum.inr ⟨b, f, q⟩ => Sum.inr ⟨b, f, q.cons e⟩) :=
  (rfl)

private theorem pathOfFirstArrow_pathFirstArrowSplit {a j : V} (p : Quiver.Path a j) :
    pathOfFirstArrow (pathFirstArrowSplit p) = p := by
  induction p with
  | nil => rfl
  | @cons c j p e ih =>
    rw [pathFirstArrowSplit_cons]
    cases hs : pathFirstArrowSplit p with
    | inl h =>
      obtain ⟨rfl⟩ := h
      rw [hs] at ih
      simp only [pathOfFirstArrow] at ih ⊢
      subst ih
      rfl
    | inr y =>
      obtain ⟨b, f, q⟩ := y
      rw [hs] at ih
      simp only [pathOfFirstArrow] at ih ⊢
      rw [Quiver.Path.comp_cons, ih]

private theorem pathFirstArrowSplit_toPath_comp {a b j : V} (e : a ⟶ b) (q : Quiver.Path b j) :
    pathFirstArrowSplit (e.toPath.comp q) = Sum.inr ⟨b, e, q⟩ := by
  induction q with
  | nil => rfl
  | @cons c j q f ih => rw [Quiver.Path.comp_cons, pathFirstArrowSplit_cons, ih]

/-- **The first-arrow decomposition of a path.** A path `a → j` is either trivial, and then `a = j`,
or a first arrow `a ⟶ b` followed by a path `b → j`, uniquely so. -/
def pathFirstArrowEquiv (a j : V) :
    Quiver.Path a j ≃ (PLift (a = j) ⊕ Σ b : V, (a ⟶ b) × Quiver.Path b j) where
  toFun := pathFirstArrowSplit
  invFun := pathOfFirstArrow
  left_inv := pathOfFirstArrow_pathFirstArrowSplit
  right_inv x := by
    cases x with
    | inl h => obtain ⟨rfl⟩ := h; rfl
    | inr y => obtain ⟨b, e, q⟩ := y; exact pathFirstArrowSplit_toPath_comp e q

/-- The trivial path is the left summand of the first-arrow decomposition. -/
@[simp]
theorem pathFirstArrowEquiv_nil (a : V) :
    pathFirstArrowEquiv a a Quiver.Path.nil = Sum.inl ⟨rfl⟩ :=
  (rfl)

/-- A path with a first arrow is the right summand of the first-arrow decomposition. -/
@[simp]
theorem pathFirstArrowEquiv_toPath_comp {a b j : V} (e : a ⟶ b) (q : Quiver.Path b j) :
    pathFirstArrowEquiv a j (e.toPath.comp q) = Sum.inr ⟨b, e, q⟩ :=
  pathFirstArrowSplit_toPath_comp e q

/-- The left summand of the first-arrow decomposition recomposes to the trivial path. -/
@[simp]
theorem pathFirstArrowEquiv_symm_inl (a : V) :
    (pathFirstArrowEquiv a a).symm (Sum.inl ⟨rfl⟩) = Quiver.Path.nil :=
  (rfl)

/-- The right summand of the first-arrow decomposition recomposes by prepending the first arrow. -/
@[simp]
theorem pathFirstArrowEquiv_symm_inr {a j : V} (b : V) (e : a ⟶ b) (q : Quiver.Path b j) :
    (pathFirstArrowEquiv a j).symm (Sum.inr ⟨b, e, q⟩) = e.toPath.comp q :=
  (rfl)

/-- **A path out of `i` is determined by its first arrow and the path after it**: two indexed paths
beginning with arrows out of `i` agree exactly when their remainders and their first arrows do.
This is the mirror image of `TauCeti.Quiver.TotalPath.mk_cons_eq_mk_cons_iff`. -/
theorem Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff {i j j' t t' : V} {a : i ⟶ j}
    {a' : i ⟶ j'} {p : _root_.Quiver.Path j t} {p' : _root_.Quiver.Path j' t'} :
    (⟨i, t', a'.toPath.comp p'⟩ : Quiver.TotalPath V) = ⟨i, t, a.toPath.comp p⟩ ↔
      (⟨j', t', p'⟩ : Quiver.TotalPath V) = ⟨j, t, p⟩ ∧ (⟨j', a'⟩ : Σ c, i ⟶ c) = ⟨j, a⟩ := by
  constructor
  · intro h
    obtain ⟨-, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
    have h' := (pathFirstArrowEquiv_toPath_comp a' p').symm.trans
      ((congrArg (pathFirstArrowEquiv i t') (eq_of_heq h)).trans
        (pathFirstArrowEquiv_toPath_comp a p))
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj (Sum.inr_injective h')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h')
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, h'⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
    obtain rfl := eq_of_heq h'
    obtain ⟨-, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
    obtain rfl := eq_of_heq h
    rfl

end TauCeti
