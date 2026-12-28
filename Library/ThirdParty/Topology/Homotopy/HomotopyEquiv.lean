/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.Path

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/HomotopyEquiv.lean). -/

public section

namespace ContinuousMap

open scoped ContinuousMap

variable {X Y Z Z' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-- Inverting a homotopy equivalence twice gives it back. -/
@[simp]
theorem HomotopyEquiv.symm_symm (e : X ≃ₕ Y) : e.symm.symm = e :=
  rfl

/-- **Path connectedness is a homotopy invariant.** A space homotopy equivalent to a path
connected space is path connected. -/
theorem HomotopyEquiv.pathConnectedSpace [PathConnectedSpace X]
    (e : X ≃ₕ Y) : PathConnectedSpace Y where
  nonempty := (PathConnectedSpace.nonempty (X := X)).map e.toFun
  joined y₀ y₁ :=
    have trace : ∀ y : Y, Joined (e.toFun (e.invFun y)) y := fun y => ⟨e.right_inv.some.evalAt y⟩
    ((trace y₀).symm.trans
        (Joined.map ⟨PathConnectedSpace.somePath (e.invFun y₀) (e.invFun y₁)⟩
          e.toFun.continuous)).trans
      (trace y₁)

/-- **The set of path components is a homotopy invariant.** A homotopy equivalence induces a
bijection of the sets of path components: the two composites are homotopic to the identity, so
they move each point within its path component. -/
def HomotopyEquiv.zerothHomotopyCongr (e : X ≃ₕ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := Quotient.map e fun _ _ h ↦ h.map e.toFun.continuous
  invFun := Quotient.map e.symm fun _ _ h ↦ h.map e.invFun.continuous
  left_inv c := Quotient.inductionOn c fun a ↦ Quotient.sound ⟨e.left_inv.some.evalAt a⟩
  right_inv c := Quotient.inductionOn c fun b ↦ Quotient.sound ⟨e.right_inv.some.evalAt b⟩

@[simp]
theorem HomotopyEquiv.zerothHomotopyCongr_mk (e : X ≃ₕ Y) (a : X) :
    e.zerothHomotopyCongr (.mk a) = .mk (e a) :=
  (rfl)

@[simp]
theorem HomotopyEquiv.zerothHomotopyCongr_symm_mk (e : X ≃ₕ Y) (b : Y) :
    e.zerothHomotopyCongr.symm (.mk b) = .mk (e.symm b) :=
  (rfl)

/-- The product of two homotopy equivalences acts componentwise. -/
@[simp]
theorem HomotopyEquiv.prodCongr_apply (h₁ : X ≃ₕ Y) (h₂ : Z ≃ₕ Z')
    (x : X × Z) : h₁.prodCongr h₂ x = (h₁ x.1, h₂ x.2) :=
  (rfl)

variable (X Y) in
/-- The projection `X × Y → X` is a homotopy equivalence when `Y` is contractible: its homotopy
inverse includes `X` at a point of `Y` to which `Y` contracts. -/
noncomputable def HomotopyEquiv.prodContractible [ContractibleSpace Y] :
    (X × Y) ≃ₕ X where
  toFun := fst
  invFun := (ContinuousMap.id X).prodMk (const X (id_nullhomotopic Y).choose)
  left_inv := by
    obtain ⟨H⟩ := (id_nullhomotopic Y).choose_spec
    exact Homotopic.symm ⟨{
      toFun q := (q.2.1, H (q.1, q.2.2))
      continuous_toFun := by fun_prop
      map_zero_left _ := by simp
      map_one_left _ := by simp }⟩
  right_inv := Homotopic.refl _

/-- The homotopy equivalence `X × Y ≃ₕ X` for contractible `Y` is the projection. -/
@[simp]
theorem HomotopyEquiv.coe_prodContractible [ContractibleSpace Y] :
    ⇑(HomotopyEquiv.prodContractible X Y) = Prod.fst :=
  (rfl)

/-- **A cylinder deforms onto each of its slices.** For a point `t` of the interval `[a, b]`, the
slice `x ↦ (x, t)` is a homotopy equivalence `X ≃ₕ X × [a, b]`, with homotopy inverse the
projection: at time `s` a point `(x, u)` is sent to `(x, t + s (u - t))`. -/
def HomotopyEquiv.prodIcc {a b : ℝ} (t : Set.Icc a b) :
    X ≃ₕ X × Set.Icc a b where
  toFun := ⟨fun x ↦ (x, t), by fun_prop⟩
  invFun := .fst
  left_inv := ⟨.refl _⟩
  right_inv := ⟨
    { toFun p := (p.2.1, ⟨t + p.1 * (p.2.2 - t), by
        obtain ⟨⟨s, hs₀, hs₁⟩, -, u, hu₀, hu₁⟩ := p
        obtain ⟨t, ht₀, ht₁⟩ := t
        constructor <;> nlinarith⟩)
      continuous_toFun := by fun_prop
      map_zero_left p := by simp
      map_one_left p := by simp }⟩

/-- The slice homotopy equivalence at `t` sends `x` to `(x, t)`. -/
@[simp]
theorem HomotopyEquiv.prodIcc_apply {a b : ℝ} (t : Set.Icc a b) (x : X) :
    HomotopyEquiv.prodIcc t x = (x, t) :=
  (rfl)

/-- The homotopy inverse of a slice homotopy equivalence is the projection. -/
@[simp]
theorem HomotopyEquiv.prodIcc_symm_apply {a b : ℝ} (t : Set.Icc a b)
    (p : X × Set.Icc a b) : (HomotopyEquiv.prodIcc t).symm p = p.1 :=
  (rfl)

end ContinuousMap
