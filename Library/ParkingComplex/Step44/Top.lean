/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Vert

@[expose] public section

/-!
# The two last levels

HAND PROOF. Assume that `R` maps the level `i` onto the level `i + 2` modulo `h + 2`. Then `R` maps
the level `h` onto the level `0`, the negatives of the white simple roots, and the level `h + 1`
onto the level `1`, the black simple roots. But `R α_i = -α_i` for `i` white and `R(-α_i) = α_i` for
`i` black. As `R` is injective on the almost positive roots, the level `h` is the set of the white
simple roots and the level `h + 1` is the set of the negatives of the black simple roots.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace Top

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i} := by
  obtain ⟨hsub, -, hshift⟩ := hL
  have hinj : Set.InjOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) := (Bridge.rphi_bijOn cs χ).injOn
  have hPw : Rphi χ '' {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} = lev χ 0 := by
    ext b
    rw [Bridge.mem_lev_zero]
    constructor
    · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, Vert.rphi_white χ hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨simpleRoot i, ⟨i, hi, rfl⟩, Vert.rphi_white χ hi⟩
  have hPb : Rphi χ '' {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i} = lev χ 1 := by
    ext b
    rw [Bridge.mem_lev_one]
    constructor
    · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, Vert.rphi_black χ hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨-simpleRoot i, ⟨i, hi, rfl⟩, Vert.rphi_black χ hi⟩
  have h0 : Rphi χ '' lev χ χ.order = lev χ 0 := by
    rw [hshift χ.order (Nat.le_succ _), Nat.mod_self]
  have hmod : (χ.order + 1 + 2) % (χ.order + 2) = 1 := by
    rw [show χ.order + 1 + 2 = 1 + (χ.order + 2) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : Rphi χ '' lev χ (χ.order + 1) = lev χ 1 := by
    rw [hshift (χ.order + 1) le_rfl, hmod]
  have hPwsub : {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ⊆ (aPos cs : Set (B →₀ ℝ)) := by
    rintro a ⟨i, -, rfl⟩
    exact Vert.simpleRoot_mem_aPos cs i
  have hPbsub : {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i} ⊆ (aPos cs : Set (B →₀ ℝ)) := by
    rintro a ⟨i, -, rfl⟩
    exact Vert.neg_simpleRoot_mem_aPos cs i
  exact ⟨(hinj.image_eq_image_iff (hsub χ.order (Nat.le_succ _)) hPwsub).1 (h0.trans hPw.symm),
    (hinj.image_eq_image_iff (hsub (χ.order + 1) le_rfl) hPbsub).1 (h1.trans hPb.symm)⟩

end Top

end F44
