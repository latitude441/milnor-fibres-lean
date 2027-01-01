/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FixedSpaceCount
public import Library.MilnorTools.NegOnePowMulEvalNeg

@[expose] public section

/-!
# The characteristic polynomial of a flat and the counts of the faces, as products over its roots

HAND PROOF. Let `X` be a flat of the arrangement and `χ(X, t)` its characteristic polynomial. It is monic of degree `dim X`. Over `ℂ` it is the product of the `t - b` over its roots, with multiplicities, and the number of the roots is `dim X`
(`card_bX`, `chiPoly_eq_prod_roots`). For a monic polynomial `p` with the roots `b` we have `(-1)^(deg p) p(-c) = ∏ (c + b)` (`neg_one_pow_mul_eval_neg`). At `c = mh + 1` and `c = mh - 1` this gives `(-1)^(dim X) χ(X, -mh - 1) = ∏ (mh + 1 + b)` and
`(-1)^(dim X) χ(X, 1 - mh) = ∏ (mh - 1 + b)`. The theorem `P2T1.unitProof_P2T1` writes the numbers of all faces and of the positive faces of the type of `X` with the left sides, so both numbers have a product form.

FIDELITY. This is a support file; it states no printed result. `W` is a finite irreducible Coxeter group and `m ≥ 1`. The roots `b` are the complex roots of the polynomial; the file does not say that they are integers.
-/

namespace HXP2T1PFAux

open P2PF

variable {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M W)

variable (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)

variable (X : Submodule ℝ (B →₀ ℝ))

variable [Fintype B]

variable (hμ : P2T1.IsMobius cs μ) (hX : P2T1.IsFlat cs X)

include hμ hX in
theorem card_bX : (bX cs μ X).card = Module.finrank ℝ X :=
  (IsAlgClosed.splits (chiPoly cs μ X)).natDegree_eq_card_roots.symm.trans
    (chiPoly_natDegree cs μ X hμ hX)

include hμ hX in
theorem chiPoly_eq_prod_roots :
    chiPoly cs μ X = ((bX cs μ X).map (fun b => Polynomial.X - Polynomial.C b)).prod :=
  (IsAlgClosed.splits (chiPoly cs μ X)).eq_prod_roots_of_monic (chiPoly_monic cs μ X hμ hX)

/-- Negating the argument of a monic complex polynomial contributes one sign per root,
including multiplicities. -/
theorem neg_one_pow_mul_eval_neg {p : Polynomial ℂ} (hp : p.Monic) (c : ℂ) :
    (-1 : ℂ) ^ p.natDegree * p.eval (-c) = (p.roots.map (fun b => c + b)).prod := by
  let s := p.roots.map (fun b => -c - b)
  have hd : p.natDegree = s.card := by
    simpa [s] using (IsAlgClosed.splits p).natDegree_eq_card_roots
  have he : p.eval (-c) = s.prod := (IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp _
  rw [hd, he, ← Multiset.prod_map_neg]
  simp [s, Multiset.map_map, neg_sub, add_comm]

include hμ hX in
theorem chiX_neg_eq_prod (c : ℤ) :
    (-1 : ℂ) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X (-c) : ℂ) =
      ((bX cs μ X).map (fun b => (c : ℂ) + b)).prod := by
  simpa only [bX, chiPoly_natDegree cs μ X hμ hX, ← Int.cast_neg, chiPoly_eval_int] using
    neg_one_pow_mul_eval_neg (chiPoly_monic cs μ X hμ hX) (c : ℂ)

end HXP2T1PFAux

namespace P2T1PF

theorem unitProof_P2T1PF : P2PF.UNIT_P2T1PF := by
  intro B W _ _ _ _ _ M cs χ hirr μ hμ X hX
  refine ⟨HXP2T1PFAux.chiPoly_eval_int cs μ X, HXP2T1PFAux.card_bX cs μ X hμ hX,
    HXP2T1PFAux.chiPoly_eq_prod_roots cs μ X hμ hX, ?_⟩
  intro m hm
  obtain ⟨_, hFall, hFpos⟩ := P2T1.unitProof_P2T1 B W M cs χ hirr μ hμ X hX m hm
  let z : ℤ := (m : ℤ) * (P2L2.hC χ : ℤ)
  have hall := HXP2T1PFAux.chiX_neg_eq_prod cs μ X hμ hX (z + 1)
  have hpos := HXP2T1PFAux.chiX_neg_eq_prod cs μ X hμ hX (z - 1)
  rw [show -(z + 1) = -z - 1 by ring] at hall
  rw [neg_sub] at hpos
  simp only [z, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hall hpos
  refine ⟨hall, ?_, hpos, ?_⟩
  · rw [← hall]
    exact_mod_cast hFall
  · rw [← hpos]
    exact_mod_cast hFpos

end P2T1PF
