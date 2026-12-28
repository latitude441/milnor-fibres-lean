/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.TypeATwo

/-!
# Example 10.4: the product of two different reflections of S_3

PRINTED WORDS (Example 10.4): "the eigenvalues of the rotations of order three are not in `μ_8`,
and the product of two different reflections is such a rotation."

The second clause is stated here (`product_of_two_reflections`): the product has order three and it
is a rotation in the coordinates `(z_1, z_2)` of Example 1.3.

READER VERDICTS

* `product_of_two_reflections`: SAME as the clause "the product of two different reflections is such a
  rotation". It also gives the diagonal form `(ε, ε⁻¹)` with `ε³ = 1`, `ε ≠ 1`. The clause on the
  eigenvalues and `μ_8` is not in it; `fix_type` has it.
* `exists_two_reflections`: it states only that two different reflections exist. It is no printed claim.

The Lean statements and their definitions were read alone, without the proofs, and then compared with
the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.TypeATwo

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {a b : B} {hB : ∀ i, i = a ∨ i = b} {hab : a ≠ b} {cs : CoxeterSystem M W}

/-- PRINTED WORDS (Example 10.4): "the product of two different reflections is such a rotation",
where "such a rotation" means "the rotations of order three".

HAND PROOF. In the coordinates `(z_1, z_2)` a reflection acts as `(ξ z_2, ξ⁻¹ z_1)` with `ξ³ = 1`
(`isRefl_iff`). Let `r`, `r'` have `ξ`, `η`. Then `r r'` acts as `(ε z_1, ε⁻¹ z_2)` with
`ε = ξ η⁻¹` (`rf_rf`), and `ε³ = ξ³ (η³)⁻¹ = 1`. If `ε = 1` then `ξ = η`, so `r` and `r'` act in
the same way, and `r = r'` because the action is faithful (`rf_inj`). So `ε ≠ 1`. Then `r r' ≠ 1`,
because `1` acts with `ε = 1` (`rt_val`), and `(r r')³ = 1`, because it acts with `ε³ = 1`
(`rt_inj`). Three is prime, so the order of `r r'` is three.

FIDELITY STATEMENT. `S_3` is given as in `ShortProofs/TypeATwo.lean`: a finite group `W` with a
Coxeter system on two generators `a`, `b` with `M a b = 3` (type `A_2`; `card_W` gives `|W| = 6`).
`a ≠ b` is an argument; it follows from `M a b = 3`. "Reflection" is `CoxeterSystem.IsReflection`
(a conjugate of a simple reflection). "Rotation" is `Rt`: `w` acts on the complexified geometric
representation, in the coordinates `T`, as `(z_1, z_2) ↦ (ε z_1, ε⁻¹ z_2)`. "Of order three" is
stated twice: `orderOf (r r') = 3`, and `ε³ = 1` with `ε ≠ 1`. The clause on the eigenvalues and
`μ_8` is not restated here (`fix_type` has its consequence). No published theorem is assumed. No other
difference. -/
theorem product_of_two_reflections (h3 : M a b = 3) {r r' : W} (hr : cs.IsReflection r)
    (hr' : cs.IsReflection r') (hne : r ≠ r') :
    orderOf (r * r') = 3 ∧ ∃ ε : ℂ, ε ^ 3 = 1 ∧ ε ≠ 1 ∧
      ∀ z, T hB hab (LINEZ.gC cs (r * r') z) =
        (ε * (T hB hab z).1, ε⁻¹ * (T hB hab z).2) := by
  obtain ⟨ξ, hξ, h⟩ := (isRefl_iff (hB := hB) (hab := hab) (cs := cs) h3 r).1 hr
  obtain ⟨η, hη, h'⟩ := (isRefl_iff (hB := hB) (hab := hab) (cs := cs) h3 r').1 hr'
  have hrt : Rt hB hab cs (r * r') (ξ * η⁻¹) := rf_rf h h'
  have h3e : (ξ * η⁻¹) ^ 3 = 1 := by rw [mul_pow, hξ, c3i hη, one_mul]
  have h1e : ξ * η⁻¹ ≠ 1 := fun he => by
    rw [mul_inv_eq_one₀ (c3 hη)] at he
    subst he
    exact hne (rf_inj h h')
  have hr1 : r * r' ≠ 1 := fun he => h1e (rt_val (he ▸ hrt) rt_one)
  have hr3 : (r * r') ^ 3 = 1 := by
    have h2 := rt_rt (rt_rt hrt hrt) hrt
    rw [← pow_two, ← pow_succ, ← pow_two, ← pow_succ, h3e] at h2
    exact rt_inj h2 rt_one
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨orderOf_eq_prime hr3 hr1, _, h3e, h1e, hrt⟩

/-- PRINTED WORDS (Example 10.4): "two different reflections". The hypotheses of
`product_of_two_reflections` can be satisfied.

HAND PROOF. The maps `(z_2, z_1)` and `(ω z_2, ω⁻¹ z_1)`, `ω = exp(2πi/3)`, are both in `W`
(`ex_rf`), both are reflections (`isRefl_iff`), and they are different because `ω ≠ 1` (`rf_val`).

FIDELITY STATEMENT. This is not a printed claim; it shows that the theorem above is not empty. -/
theorem exists_two_reflections (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (h3 : M a b = 3) :
    ∃ r r' : W, cs.IsReflection r ∧ cs.IsReflection r' ∧ r ≠ r' := by
  obtain ⟨r, h⟩ := ex_rf (hB := hB) (hab := hab) (cs := cs) h3 (ξ := 1) (one_pow 3)
  obtain ⟨r', h'⟩ := ex_rf (hB := hB) (hab := hab) (cs := cs) h3 om_cube
  refine ⟨r, r', (isRefl_iff (hB := hB) (hab := hab) (cs := cs) h3 r).2 ⟨_, one_pow 3, h⟩,
    (isRefl_iff (hB := hB) (hab := hab) (cs := cs) h3 r').2 ⟨_, om_cube, h'⟩, fun he => ?_⟩
  exact om_ne (rf_val (he ▸ h) h').symm

end MilnorFibres.TypeATwo
end
#print axioms MilnorFibres.TypeATwo.product_of_two_reflections
#print axioms MilnorFibres.TypeATwo.exists_two_reflections
