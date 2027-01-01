/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared
public import Library.ParkingComplex.Step47.HalfApi

@[expose] public section

/-!
# The order of `R` on the almost positive roots

HAND PROOF. Let the `h + 2` levels be a partition of the almost positive roots, and let `a` be in
the level `i`. By the formula `R^k a = (-1)^q c^(k-q) a`, with `q` the quotient of `i + 2k` by `h +
2`, for `k = h + 2` we have `q = 2`. So `R^(h+2) a = c^h a = a`.

If `R^d a = a`, the root `a` is in the level `i` and in the level `(i + 2d) mod (h + 2)`. As the
levels are disjoint, these are equal, so `h + 2` divides `2d`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace OrdApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_order_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    (∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) ∧
      ∀ d : ℕ, ∀ a ∈ aPos cs, (Rphi χ)^[d] a = a → (χ.order + 2) ∣ 2 * d := by
  refine ⟨fun a ha => ?_, fun d a ha hd => ?_⟩
  ·
    obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha
    have hinv := (HalfApi.iterate_eq cs χ hL hi hai (χ.order + 2)).2
    have hq : (i + 2 * (χ.order + 2)) / (χ.order + 2) = 2 := by
      rw [show i + 2 * (χ.order + 2) = i + (χ.order + 2) * 2 by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < χ.order + 2), Nat.div_eq_of_lt (by omega : i < χ.order + 2),
        zero_add]
    have hc : (χ.prod true * χ.prod false) ^ χ.order = 1 := pow_orderOf_eq_one _
    rw [hq, show χ.order + 2 - 2 = χ.order by omega, hc, F16.Glue.geometricRepresentation_one_apply,
      neg_one_sq, one_smul] at hinv
    exact hinv
  ·
    obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha
    have hk := Shared.lev_iterate cs χ hL hi hai d
    rw [hd] at hk
    have hr := Nat.mod_lt (i + 2 * d) (by omega : 0 < χ.order + 2)
    have he : (i + 2 * d) % (χ.order + 2) = i := Shared.lev_unique cs χ hL (by omega) hi hk hai
    have he' : (i + 2 * d) % (χ.order + 2) = i % (χ.order + 2) := by
      rw [he, Nat.mod_eq_of_lt (by omega : i < χ.order + 2)]
    have hz := Nat.sub_mod_eq_zero_of_mod_eq he'
    rw [Nat.add_sub_cancel_left] at hz
    exact Nat.dvd_of_mod_eq_zero hz

end Exports

end OrdApi

end F47
