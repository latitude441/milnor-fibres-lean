/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.LptLinearIndependentOfFace

@[expose] public section

/-!
# Definitions for a module model of the labels, and one lemma on injective modules

HAND PROOF. The file contains definitions and one lemma. `dv χ a = c_w a` is the root of the label `a` in the normalisation of dimension vectors; `ModLab` are the labels with `dv ≥ 0`, `LastLab` the others. `HerdModel` is the structure of a finite-dimensional hereditary algebra with an indecomposable
module for each label of the first kind and an injective indecomposable module for each label of the second kind, with the properties of dimension vectors, Euler form, translation and compatibility as fields. The file does not prove that such a model exists.
Lemma `extZero_injective`: if `X` is an injective module, each short exact sequence `0 → X → Y → N → 0` splits. The identity of `X` extends along the injection `X → Y` to a map `Y → X`; this is a left inverse of the injection, and an exact sequence with a left inverse has a right inverse of the surjection.

FIDELITY. This is a support file. It states no printed result.
-/

namespace P6HLAY

open F1 F16 P6V

open scoped ModuleCat.Algebra

attribute [local instance] F16.CPFVtx.linearOrder

section Labels

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `d_a = c_w a`: the root of the label `a` in the normalisation of the dimension vectors. -/
noncomputable def dv (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (χ.prod false) a

def ModLab (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop := a ∈ aPos cs ∧ IsNonneg (dv χ a)

/-- A last label: an almost positive root `a` with `d_a` not positive (then `d_a` is minus a dimension vector of an injective). -/
def LastLab (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop := a ∈ aPos cs ∧ ¬ IsNonneg (dv χ a)

end Labels

section Modules

variable {H : Type} [Ring H]

def IsHeredRing (H : Type) [Ring H] : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module H P] [Module.Projective H P] (Q : Submodule H P), Module.Projective H Q

/-- `Ext^1(N, X) = 0`: every short exact sequence `0 → X → E → N → 0` splits. -/
def ExtZero (N X : ModuleCat.{0} H) : Prop :=
  ∀ (E : ModuleCat.{0} H) (f : X →ₗ[H] E) (g : E →ₗ[H] N), Function.Injective f → Function.Surjective g →
    Function.Exact f g → ∃ s : N →ₗ[H] E, g.comp s = LinearMap.id

/-- `Hom(N, X) = 0`. -/
def HomZero (N X : ModuleCat.{0} H) : Prop := ∀ f : N →ₗ[H] X, f = 0

def IndecMod (N : ModuleCat.{0} H) : Prop :=
  Nontrivial N ∧ ∀ p q : Submodule H N, IsCompl p q → p = ⊥ ∨ q = ⊥

end Modules

section Model

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

structure HerdModel (χ : Bicolouring cs) where
  /-- the base field (algebraically closed for the simply laced types, finite for the species types) -/
  k : Type
  [fieldk : Field k]
  /-- the finite-dimensional hereditary algebra -/
  H : Type
  [ringH : Ring H]
  [algH : Algebra k H]
  [finH : Module.Finite k H]
  hered : IsHeredRing H
  Mo : (B →₀ ℝ) → ModuleCat.{0} H
  fin_Mo : ∀ a, ModLab χ a → Module.Finite H (Mo a)
  indec_Mo : ∀ a, ModLab χ a → IndecMod (Mo a)
  inj_Mo : ∀ a b, ModLab χ a → ModLab χ b → Nonempty (Mo a ≅ Mo b) → a = b
  all_Mo : ∀ N : ModuleCat.{0} H, Module.Finite H N → IndecMod N → ∃ a, ModLab χ a ∧ Nonempty (N ≅ Mo a)
  S : B → ModuleCat.{0} H
  simple_S : ∀ i, IsSimpleModule H (S i)
  inj_S : ∀ i j, Nonempty (S i ≅ S j) → i = j
  all_S : ∀ N : ModuleCat.{0} H, IsSimpleModule H N → ∃ i, Nonempty (N ≅ S i)
  /-- dimension vectors -/
  dimv : ModuleCat.{0} H → B → ℕ
  dimv_S : ∀ i, dimv (S i) = Pi.single i 1
  dimv_add : ∀ (X Y Z : ModuleCat.{0} H), Module.Finite H Y → ∀ (f : X →ₗ[H] Y) (g : Y →ₗ[H] Z),
    Function.Injective f → Function.Surjective g → Function.Exact f g → dimv Y = dimv X + dimv Z
  /-- the lengths of the crystallographic simple roots `t_i α_i` -/
  t : B → ℝ
  t_pos : ∀ i, 0 < t i
  t_sq : ∀ i, t i ^ 2 = (Module.finrank k (S i ⟶ S i) : ℝ)
  /-- the factor of the chain of a label (crystallographic `l_a` = `lam a` times the library `l_a`) -/
  lam : (B →₀ ℝ) → ℝ
  lam_pos : ∀ a, ModLab χ a → 0 < lam a
  dimv_Mo : ∀ a, ModLab χ a → ∀ i, (dimv (Mo a) i : ℝ) * t i = lam a * dv χ a i
  /-- the Euler form on the simple basis -/
  ev : B → B → ℤ
  euler : ∀ (N X P0 P1 : ModuleCat.{0} H), Module.Finite H N → Module.Finite H X → Module.Finite H P0 →
    Module.Finite H P1 → Module.Projective H P0 → Module.Projective H P1 → ∀ (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N),
    Function.Injective f → Function.Surjective g → Function.Exact f g →
      (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
        = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * ev i j
  /-- the symmetrised Euler form is the crystallographic inner product -/
  ev_sym : ∀ i j, ((ev i j + ev j i : ℤ) : ℝ)
    = 2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)
  Inj : B → ModuleCat.{0} H
  fin_Inj : ∀ i, Module.Finite H (Inj i)
  injective_Inj : ∀ i, Module.Injective H (Inj i)
  indec_Inj : ∀ i, IndecMod (Inj i)
  soc_Inj : ∀ i, ∃ f : S i →ₗ[H] Inj i, Function.Injective f
  /-- the node of a last label `a` (`X_a = I_(node a)[-1]`) -/
  node : (B →₀ ℝ) → B
  node_bij : Set.BijOn node {a | LastLab χ a} Set.univ
  dimv_Inj : ∀ a, LastLab χ a → ∃ μ : ℝ, 0 < μ ∧ ∀ i, (dimv (Inj (node a)) i : ℝ) * t i = -(μ * dv χ a i)
  /-- `τ⁻ M_(Ra) = M_a` and the Auslander-Reiten formula `Ext^1(N, M_(Ra)) = 0 ↔ Hom(M_a, N) = 0` -/
  translate : ∀ a b, ModLab χ a → ModLab χ b → Rphi χ a = b → ∀ N : ModuleCat.{0} H, Module.Finite H N →
    (ExtZero N (Mo b) ↔ HomZero (Mo a) N)
  injective_of_first : ∀ b, ModLab χ b → (¬ ∃ a, ModLab χ a ∧ Rphi χ a = b) → Module.Injective H (Mo b)
  /-- every indecomposable is exceptional: no self-extensions -/
  rigid : ∀ a, ModLab χ a → ExtZero (Mo a) (Mo a)
  compat_mod : ∀ a b, ModLab χ a → ModLab χ b → a ≠ b →
    ((Compat χ a b ∧ Compat χ b a) ↔ (ExtZero (Mo a) (Mo b) ∧ ExtZero (Mo b) (Mo a)))
  compat_last : ∀ a b, ModLab χ a → LastLab χ b → ((Compat χ a b ∧ Compat χ b a) ↔ HomZero (Mo a) (Inj (node b)))
  /-- (3.2), any two last labels are compatible -/
  compat_lasts : ∀ a b, LastLab χ a → LastLab χ b → a ≠ b → Compat χ a b

attribute [instance] HerdModel.fieldk HerdModel.ringH HerdModel.algH HerdModel.finH

variable {χ : Bicolouring cs}

end Model

end P6HLAY

namespace P6P34.Dictionary

open F1 F16 P6V P6HLAY

open scoped ModuleCat.Algebra

open Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

section

variable {H : Type} [Ring H]

theorem extZero_injective (N X : ModuleCat.{0} H) (hi : Module.Injective H X) :
    ExtZero N X := by
  intro Y f g hf hg he
  letI : Module.Injective H X := hi
  obtain ⟨r, hr⟩ := Module.Injective.out f hf (LinearMap.id : X →ₗ[H] X)
  exact ((he.split_tfae hf hg).out 1 2 rfl rfl).mpr ⟨r, LinearMap.ext hr⟩

end

variable (h : HerdModel χ)

end P6P34.Dictionary
