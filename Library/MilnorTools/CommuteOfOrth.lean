/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.CosNonnegOfNeOne
public import Mathlib
public import Library.MilnorTools.ReflApply
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step13.Para
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.LayerCounts
public import Library.MilnorTools.PCEqInterHOfIsComp

@[expose] public section

/-!
# A finite irreducible reflection group, given by its roots

HAND PROOF. The structure `RS` holds a finite irreducible root system on ℝⁿ with its simple roots and a bipartition of them. The file defines the coefficients of a root, the positive roots and the reflection group W, and it proves that W is finite.
(1) The generators of W keep the set Φ of the roots, and each reflection is its own inverse. By induction over the group, each element of W keeps Φ (`W_stable`).
(2) Φ spans the space. So an element of W is determined by its permutation of the finite set Φ, and W is finite.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

open scoped InnerProductSpace

open Module

namespace P7ODDRD

noncomputable section

variable {n : ℕ}

/-- `V = ℝⁿ` with its inner product. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The orthogonal group `O(V)`. -/
abbrev OG (n : ℕ) := V n ≃ₗᵢ[ℝ] V n

/-- An orthogonal map as a linear map. -/
def lin (g : OG n) : Module.End ℝ (V n) := g.toLinearEquiv.toLinearMap

/-- `t_a`: the orthogonal reflection that sends `a` to `-a`. -/
def refl (a : V n) : OG n := (Submodule.span ℝ {a})ᗮ.reflection

/-- A finite irreducible reflection group on `V = ℝⁿ`: its roots `Φ` (reduced, any lengths),
simple roots `α i`, and a bipartition `I = J ⊔ J'` of the Coxeter graph. -/
structure RS (n : ℕ) where
  Φ : Set (V n)
  fin : Φ.Finite
  ne0 : (0 : V n) ∉ Φ
  span : Submodule.span ℝ Φ = ⊤
  stable : ∀ a ∈ Φ, ∀ b ∈ Φ, refl a b ∈ Φ
  reduced : ∀ a ∈ Φ, ∀ c : ℝ, c • a ∈ Φ → c = 1 ∨ c = -1
  α : Fin n → V n
  αmem : ∀ i, α i ∈ Φ
  αind : LinearIndependent ℝ α
  αpos : ∀ b ∈ Φ, ∃ c : Fin n → ℝ, (b = ∑ i, c i • α i ∨ b = -∑ i, c i • α i) ∧ ∀ i, 0 ≤ c i
  npos : 0 < n
  irr : ∀ K : Finset (Fin n), (∀ i ∈ K, ∀ j ∉ K, ⟪α i, α j⟫_ℝ = 0) → K = ∅ ∨ K = Finset.univ
  J : Finset (Fin n)
  Jorth : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ⟪α i, α j⟫_ℝ = 0
  J'orth : ∀ i ∉ J, ∀ j ∉ J, i ≠ j → ⟪α i, α j⟫_ℝ = 0

namespace RS

variable (R : RS n)

/-- The reflection group `W`. -/
def W : Subgroup (OG n) := Subgroup.closure (refl '' R.Φ)

end RS

end

end P7ODDRD

end

section

open scoped InnerProductSpace

open Module

namespace P7ODDRD

noncomputable section

open Classical

namespace RS

variable {n : ℕ} (R : RS n)

/-- coefficient of `α_i` in `v` -/
def coeff (i : Fin n) (v : V n) : ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, R.npos⟩⟩
  (basisOfLinearIndependentOfCardEqFinrank R.αind (by simp)).repr v i

/-- positive roots -/
def IsPos (b : V n) : Prop := b ∈ R.Φ ∧ ∀ i, 0 ≤ R.coeff i b

variable {m : ℕ}

end RS

end

end P7ODDRD

end

section


set_option linter.deprecated false

open scoped InnerProductSpace

open Module

namespace P7ODDRD

namespace RS

variable {n : ℕ} (R : RS n)

theorem lin_inj' {g h : OG n} (e : lin g = lin h) : g = h := by
  ext1 x; exact congrArg (fun f : Module.End ℝ (V n) => f x) e

theorem W_stable {w : OG n} (hw : w ∈ R.W) : ∀ a ∈ R.Φ, w a ∈ R.Φ := by
  induction hw using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨b, hb, rfl⟩ := hx; exact fun a ha => R.stable b hb a ha
  | inv_mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    intro a ha
    have : (refl b)⁻¹ = refl b := by
      ext1 v; exact (LinearIsometryEquiv.symm_apply_eq _).2 (Submodule.reflection_reflection _ v).symm
    rw [this]; exact R.stable b hb a ha
  | one => intro a ha; exact ha
  | mul x y _ _ hx hy => intro a ha; exact hx _ (hy a ha)

noncomputable instance : Finite R.W := by
  haveI : Finite R.Φ := R.fin
  refine Finite.of_injective (fun (w : R.W) (a : R.Φ) => (⟨w.1 a.1, R.W_stable w.2 a.1 a.2⟩ : R.Φ)) ?_
  intro w w' h
  apply Subtype.ext
  apply lin_inj'
  apply LinearMap.ext_on R.span
  intro a ha
  exact congrArg Subtype.val (congrFun h ⟨a, ha⟩)

end RS

end P7ODDRD

end
