/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared

@[expose] public section

/-!
# A formula for the powers of `R`

HAND PROOF. Let `a` be in the level `i ≤ h + 1`, and let `q` be the quotient of `i + 2k` by `h + 2`.
Then `q ≤ k` and `R^k a = (-1)^q c^(k-q) a`.

Induction on `k`. The root `R^k a` is in the level `(i + 2k) mod (h + 2)`. If this level is below
`h`, then `R` acts as `c` and `q` does not change. If it is `h` or `h + 1`, then `R` acts as `-1`
and `q` becomes larger by one. In both cases the formula for `k + 1` follows.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace HalfApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- No wrap: if `x mod n + 2 < n` then `(x + 2) / n = x / n`. -/
theorem div_step_low {x n : ℕ} (hn : 0 < n) (hx : x % n + 2 < n) : (x + 2) / n = x / n := by
  have h1 := Nat.div_add_mod x n
  have h2 : x + 2 = (x % n + 2) + n * (x / n) := by omega
  rw [h2, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, zero_add]

/-- Wrap: if `n ≤ x mod n + 2` (and `2 ≤ n`) then `(x + 2) / n = x / n + 1`. -/
theorem div_step_top {x n : ℕ} (hn : 2 ≤ n) (hx : n ≤ x % n + 2) : (x + 2) / n = x / n + 1 := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.mod_lt x (by omega : 0 < n)
  have h3 : n * (x / n + 1) = n * (x / n) + n := Nat.mul_succ n (x / n)
  have h4 : x + 2 = (x % n + 2 - n) + n * (x / n + 1) := by omega
  rw [h4, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), zero_add]

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- **THE KEY INVARIANT** (relative to (L1); any parity of `h`; no irreducibility): for `a ∈ Π^(i)`, `i ≤ h + 1`,
and `q_k = (i + 2k) / (h + 2)` (the number of top-level steps among the first `k`): `q_k ≤ k` and
`R^k a = (-1)^(q_k) σ(c^(k - q_k)) a`. Step: `R^k a ∈ Π^((i + 2k) mod (h + 2))` (`Shared.lev_iterate`); below `h`,
`R = σ(c)` (`Shared.rphi_low`) and `q` stays; on `h`, `h + 1`, `R = -1` (`Shared.rphi_top`) and `q` grows by one. -/
theorem iterate_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) (k : ℕ) :
    (i + 2 * k) / (χ.order + 2) ≤ k ∧
      (Rphi χ)^[k] a = ((-1 : ℝ) ^ ((i + 2 * k) / (χ.order + 2))) •
        F16.CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (k - (i + 2 * k) / (χ.order + 2))) a := by
  induction k with
  | zero =>
    have h0 : (i + 2 * 0) / (χ.order + 2) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    refine ⟨le_rfl, ?_⟩
    rw [Function.iterate_zero_apply, pow_zero, one_smul, Nat.sub_self, pow_zero,
      F16.Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    obtain ⟨hq, hk⟩ := ih
    have hmem := Shared.lev_iterate cs χ hL hi ha k
    have hn : 0 < χ.order + 2 := by omega
    have hr := Nat.mod_lt (i + 2 * k) hn
    have he : i + 2 * (k + 1) = i + 2 * k + 2 := by ring
    rw [Function.iterate_succ_apply', he]
    by_cases hlow : (i + 2 * k) % (χ.order + 2) < χ.order
    ·
      have hd := div_step_low hn (by omega : (i + 2 * k) % (χ.order + 2) + 2 < χ.order + 2)
      rw [hd]
      refine ⟨by omega, ?_⟩
      rw [Shared.rphi_low cs χ hL hlow hmem, hk, map_smul,
        ← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ',
        show k + 1 - (i + 2 * k) / (χ.order + 2) = k - (i + 2 * k) / (χ.order + 2) + 1 by omega]
    ·
      have hd := div_step_top (by omega : 2 ≤ χ.order + 2)
        (by omega : χ.order + 2 ≤ (i + 2 * k) % (χ.order + 2) + 2)
      rw [hd]
      refine ⟨by omega, ?_⟩
      have htop : (Rphi χ)^[k] a ∈ lev χ χ.order ∪ lev χ (χ.order + 1) := by
        rcases (show (i + 2 * k) % (χ.order + 2) = χ.order ∨
            (i + 2 * k) % (χ.order + 2) = χ.order + 1 by omega) with h1 | h1
        · rw [h1] at hmem
          exact Or.inl hmem
        · rw [h1] at hmem
          exact Or.inr hmem
      rw [Shared.rphi_top cs χ hL htop, hk, pow_succ, mul_neg_one, neg_smul,
        show k + 1 - ((i + 2 * k) / (χ.order + 2) + 1) = k - (i + 2 * k) / (χ.order + 2) by omega]

end Internal

end HalfApi

end F47
