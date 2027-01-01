/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# The map `1 - c` is bijective

HAND PROOF. Two simple reflections with `m_ij = 2` commute: `(s_i s_j)² = 1` gives `s_i s_j = (s_i
s_j)⁻¹ = s_j s_i`.

`one_sub_cox_bijective`: let `c` be the product of the simple reflections of one colour and then of
the other colour. A vector `v` with `v - c v = 0` is fixed by `c`, and a vector that `c` fixes is
`0` (this is taken from another file). So `1 - c` is injective, and it is surjective because the
space has finite dimension. So for each `a` there is a vector `x` with `x - c x = a`, and `x_a` is
chosen as such a vector.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

namespace Opt

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Two simple reflections with `m_ij = 2` commute: `(s_i s_j)^2 = 1` gives `s_i s_j = (s_i s_j)⁻¹ = s_j s_i`. -/
theorem commute_simple_of_eq_two (cs : CoxeterSystem M W) {i j : B} (h : M i j = 2) :
    Commute (cs.simple i) (cs.simple j) := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    have hp := cs.simple_mul_simple_pow i j
    rwa [h] at hp
  rw [pow_two] at h2
  have hinv : (cs.simple i * cs.simple j)⁻¹ = cs.simple i * cs.simple j :=
    inv_eq_of_mul_eq_one_right h2
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at hinv
  exact hinv.symm

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  have hinj : Function.Injective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact Glue.lemma0_fix cs χ v hv.symm
  have hsurj : Function.Surjective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) :=
    LinearMap.injective_iff_surjective.1 hinj
  refine ⟨⟨hinj, hsurj⟩, fun a => ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  rw [LinearMap.sub_apply, LinearMap.id_apply] at hx
  exact Classical.epsilon_spec (p := fun x : B →₀ ℝ =>
    x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) ⟨x, hx⟩

end Exports

end Opt

end F16
