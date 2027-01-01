/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step26.Defs
public import Library.ParkingComplex.Step9.PlaneAlg

@[expose] public section

/-!
# Two positivity statements

HAND PROOF. `seqPos`: let `p ≥ 3` and `k < p`, and let `u_k` be the sequence with `u_k sin(π/p) =
sin(kπ/p)`. Then `u_k + u_(k+1) > 0`: `sin(kπ/p)` and `sin((k+1)π/p)` are `≥ 0`, one of them is
positive, and `sin(π/p) > 0`.

`pairPos`: let `x` satisfy `B(α_i, x) > 0` for all `i`, and let `β` be a root with `B(β, x) > 0`. If
`β` had all coordinates `≤ 0`, then `B(β, x) = ∑ β_k B(α_k, x) ≤ 0`, a contradiction. So `β` is a
positive root.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace Seq

section SinSigns

/-- `0 < sin (m π / p)` for `0 < m < p` (with `m π / p` written `m * (π / p)`, as in `planeSeq_mul_sin'`). -/
theorem sin_natMul_pi_div_pos {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) :
    0 < Real.sin ((m : ℝ) * (Real.pi / (p : ℝ))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hmp)
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hmp' : (m : ℝ) < (p : ℝ) := by exact_mod_cast hmp
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos hm (div_pos Real.pi_pos hp0)
  · rw [mul_div_assoc', div_lt_iff₀ hp0]
    nlinarith [Real.pi_pos]

/-- `0 ≤ sin (m π / p)` for `m ≤ p` and `0 < p`. -/
theorem sin_natMul_pi_div_nonneg {p m : ℕ} (hp : 0 < p) (hmp : m ≤ p) :
    0 ≤ Real.sin ((m : ℝ) * (Real.pi / (p : ℝ))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmp' : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmp
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (Nat.cast_nonneg m) (div_pos Real.pi_pos hp0).le
  · rw [mul_div_assoc', div_le_iff₀ hp0]
    nlinarith [Real.pi_pos]

end SinSigns

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem seqPos : Defs.SeqPos := by
  intro p k hp hk
  have hp0 : 0 < p := by omega
  have hsin : 0 < Real.sin (Real.pi / (p : ℝ)) := by
    have h := sin_natMul_pi_div_pos (p := p) (m := 1) Nat.one_pos (by omega)
    rwa [Nat.cast_one, one_mul] at h
  have h1 := F9.PlaneAlg.planeSeq_mul_sin' (Real.pi / (p : ℝ)) k
  have h2 := F9.PlaneAlg.planeSeq_mul_sin' (Real.pi / (p : ℝ)) (k + 1)
  have hs1 := sin_natMul_pi_div_nonneg (m := k) hp0 hk.le
  have hs2 := sin_natMul_pi_div_nonneg (m := k + 1) hp0 hk
  have hsum : 0 < Real.sin ((k : ℝ) * (Real.pi / (p : ℝ))) +
      Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / (p : ℝ))) := by
    rcases Nat.eq_zero_or_pos k with h0 | hkpos
    · have h := sin_natMul_pi_div_pos (p := p) (m := k + 1) (Nat.succ_pos k) (by omega)
      linarith
    · have h := sin_natMul_pi_div_pos (p := p) (m := k) hkpos hk
      linarith
  have hprod : 0 < (F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) k +
      F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) (k + 1)) * Real.sin (Real.pi / (p : ℝ)) := by
    rw [add_mul, h1, h2]
    exact hsum
  by_contra hneg
  have hle : F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) k +
      F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) (k + 1) ≤ 0 := not_lt.mp hneg
  have h3 := mul_le_mul_of_nonneg_right hle hsin.le
  rw [zero_mul] at h3
  linarith

theorem pairPos (cs : CoxeterSystem M W) : Defs.PairPos cs := by
  intro β hβ x hx hpos
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · exact (Glue.mem_positiveRoots_iff cs β).2 ⟨hβ, hnn⟩
  · exfalso
    rw [Glue.form_eq_sum (M := M) β x] at hpos
    have hle : ∑ k ∈ β.support, β k * CoxeterMatrix.geometricForm M (simpleRoot k) x ≤ 0 :=
      Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hnp k) (hx k).le
    exact absurd hpos (not_lt.mpr hle)

end Exports

end Seq

end F26
