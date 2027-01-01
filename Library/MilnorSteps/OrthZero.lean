/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FlatHomeo

@[expose] public section

/-!
# Roots, mirrors and reflections

HAND PROOF. The file defines the roots `u α_i`, the vectors of walls, and the points on a mirror. A reflection `u s_i u⁻¹` acts by `v ↦ v - ⟨β, v⟩ β` with `β = u α_i`, because `s_i` acts by this formula with `α_i` and `u` keeps the form; `β ≠ 0` because `α_i ≠ 0` (`rf_root'`). In the same way each root belongs to a reflection (`root_rf`). If `β ≠ 0`, then `v` is fixed exactly if `⟨β, v⟩ β = 0`, that is `⟨β, v⟩ = 0` (`ref_fix`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

namespace PLZ5

open F1 F16 FUSSPL VIII11M FLATCHARTS

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-- `b` is a root of `W`: `b = u α_i` -/
def IsRoot (cs : CoxeterSystem M W) (b : B →₀ ℝ) : Prop := ∃ (u : W) (i : B), b = F16.CoxeterSystem.geometricRepresentation cs u (simpleRoot i)

/-- `b` is orthogonal to the vectors of all vertices of `A` other than `v`, and not orthogonal to the vector of `v` -/
def WallVec (M : CoxeterMatrix B) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (v : Set ((ℤ × B) × (B →₀ ℝ))) (b : B →₀ ℝ) : Prop :=
  (∀ e ∈ A, e ≠ v → ∀ q ∈ e, ip M b q.2 = 0) ∧ ∀ q ∈ v, ip M b q.2 ≠ 0

/-- the point `z = p + i q` is on the mirror of `b` -/
def OnM (M : CoxeterMatrix B) (b : B →₀ ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop := ip M b z.1 = 0 ∧ ip M b z.2 = 0

end Defs

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the root of a reflection, as a root -/
theorem rf_root' {w : W} (hw : IsRf cs w) : ∃ β : V, IsRoot cs β ∧ β ≠ 0 ∧ ∀ v, ρ cs w v = v - ip M β v • β := by
  obtain ⟨u, i, rfl⟩ := hw
  refine ⟨ρ cs u (simpleRoot i), ⟨u, i, rfl⟩, fun h => ?_, fun v => ?_⟩
  · have := congrArg (ρ cs u⁻¹) h
    rw [rho_inv, map_zero] at this
    have h2 := DFunLike.congr_fun this i
    unfold simpleRoot at h2
    simp at h2
  · rw [rho_mul, rho_mul, rho_simple, map_sub, map_smul, rho_inv']
    congr 2
    rw [← ip_rho (cs := cs) u, rho_inv']

theorem root_rf {b : V} (h : IsRoot cs b) : ∃ w, IsRf cs w ∧ ∀ v, ρ cs w v = v - ip M b v • b := by
  obtain ⟨u, i, rfl⟩ := h
  refine ⟨_, ⟨u, i, rfl⟩, fun v => ?_⟩
  rw [rho_mul, rho_mul, rho_simple, map_sub, map_smul, rho_inv']
  congr 2
  rw [← ip_rho (cs := cs) u, rho_inv']

theorem ref_fix {w : W} {β : V} (h0 : β ≠ 0) (h : ∀ v, ρ cs w v = v - ip M β v • β) (v : V) : ρ cs w v = v ↔ ip M β v = 0 := by
  rw [h, sub_eq_self, smul_eq_zero]
  exact ⟨fun h => h.resolve_right h0, Or.inl⟩

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

end Prf

end PLZ5
