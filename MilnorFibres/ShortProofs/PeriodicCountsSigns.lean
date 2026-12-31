/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FixedCounts
import MilnorFibres.ShortProofs.PeriodicPointsSigns

/-!
# The fixed points of `q^r` under the larger group, for every map `q` of Proposition 6.1 (Theorem 6.11)

This is `subgroup_counts` of the module `FixedCounts`, with the hypothesis `IsPrintedMap` of the module `PeriodicPointsSigns` in the place of `EVEN.IsQ`. So it is for `q` with either sign.

HAND PROOF. The proof of `subgroup_counts` uses four properties of `q`: the degree, that `q` commutes with `W`, that `q(z) = 0` only for `z = 0`, and that the fixed points of `q^r` are simple. The first two are clauses of `IsPrintedMap`. By `real_multiple` we have `q = c q_0` with `c ≠ 0` and a map `q_0` with `EVEN.IsQ`, so `q(z) = 0` gives `q_0(z) = 0` and `z = 0`. The last one is `printed_iterate_simple`.

FIDELITY. The conclusion is word for word the one of `subgroup_counts`; see that module for the comparison with the printed Theorem 6.11. The divisor `d` is the printed `e`. No theorem is assumed.
-/

open MvPolynomial Module Matrix Set Filter Topology

noncomputable section

namespace MilnorFibres.PeriodicPoints

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem data_printed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) {q : B → MvPolynomial B ℂ} (hq : IsPrintedMap cs χ (j + 1) q) : Data cs ((j + 1) * χ.order + 1) q := by
  obtain ⟨q₀, h0, hQ⟩ := (periodic_points hM χ j).1
  obtain ⟨c, hc, h⟩ := real_multiple hM hq hQ
  have H := data_q χ j h0 hQ
  refine ⟨H.two, hq.hom, fun w z => ?_, fun z hz => H.zero z (funext fun i => ?_)⟩
  · have h1 := hq.equi w z
    rwa [EVMIL.wC_gC, EVMIL.wC_gC] at h1
  · have h1 : eval z (q i) = 0 := congrFun hz i
    rw [h i, map_mul, eval_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hc)

/-- **Theorem 6.11 for each printed map `q`, with either sign.** -/
theorem subgroup_counts_printed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) {q : B → MvPolynomial B ℂ} (hq : IsPrintedMap cs χ (j + 1) q) (r : ℕ) [NeZero r] :
    letI := bigAct (data_printed hM χ j hq) (r := r)
    (∀ (w : W) (ζ : rootsOfUnity (((j + 1) * χ.order + 1) ^ r - 1) ℂ) (x : Fixed q r), (el (cs := cs) (κ := (j + 1) * χ.order + 1) (r := r) w ζ • x).1 = ((ζ : ℂˣ) : ℂ) • LINEZ.gC cs w x.1) ∧
    (∀ x : Fixed q r, (tt cs ((j + 1) * χ.order + 1) r • x).1 = pmap q x.1) ∧
    (∀ (w : W) (ζ : rootsOfUnity (((j + 1) * χ.order + 1) ^ r - 1) ℂ), tt cs ((j + 1) * χ.order + 1) r * el w ζ * (tt cs ((j + 1) * χ.order + 1) r)⁻¹ = el w (ζ ^ ((j + 1) * χ.order + 1))) ∧
    ∀ L : Subgroup (Big cs ((j + 1) * χ.order + 1) r),
      (∃ d, 1 ≤ d ∧ d ∣ r ∧ L.map SemidirectProduct.rightHom = Subgroup.zpowers (gen ^ d)) ∧
      ∀ d, 1 ≤ d → d ∣ r → L.map SemidirectProduct.rightHom = Subgroup.zpowers (gen ^ d) →
        {x : Fixed q r | ∀ l ∈ L, l • x = x}.ncard = ((j + 1) * χ.order + 1) ^ (d * finrank ℂ (fixE L)) := by
  let _ := bigAct (data_printed hM χ j hq) (r := r)
  have hκ1 : 1 ≤ (j + 1) * χ.order + 1 := by omega
  have e : ((gen : Multiplicative (ZMod r)).toAdd).val = 1 % r := by have := gen_val (r := r) 1; rwa [pow_one] at this
  refine ⟨fun w ζ x => ?_, fun x => ?_, fun w ζ => ?_, fun L => ⟨image_generated L, fun d hd1 hdr hL => ?_⟩⟩
  · exact el_smul (data_printed hM χ j hq) w ζ x
  · rw [big_val (data_printed hM χ j hq), tt, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_smul, e, per_mod x.2]; rfl
  · refine (tt_conj (w, ζ)).trans (congrArg SemidirectProduct.inl (Prod.ext rfl ?_))
    show ζ ^ _ ^ 1 = _
    rw [pow_one]
  · exact count_fixed (data_printed hM χ j hq) (fun z hz v hv => printed_iterate_simple hM χ j hq (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)) hz hv) L hd1 hdr hL

end MilnorFibres.PeriodicPoints

end

#print axioms MilnorFibres.PeriodicPoints.subgroup_counts_printed
