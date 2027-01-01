/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorLevels.MobiusExists
public import Library.MilnorLevels.CharacteristicSign
public import Library.MilnorLevels.ClusterNumber
public import Library.MilnorTools.CharacteristicEqSignedFixedSpaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Remark 9.1 (the quotient by W): the number of the (m-1)-clusters

PRINTED TEXT:
\begin{remark}
\emph{The quotient by $W$.} If we divide both sides of Theorem 1.1 by $W$, we get a $\mu_D$-homotopy equivalence between the generalized cluster complex of Fomin and Reading, with its rotation, and a fibre in the space $\VC/W\cong\C^n$. Indeed, two faces of $\Delta$ with the same $m$-labels are $\{[b;ul_b]\}$ and $\{[b;u'l_b]\}$, so $u'u^{-1}$ maps one to the other, and $|\Delta|/W$ is the realization of the complex of the $m$-clusters. If $P=\bar P(p_1,\dots,p_n)$ with basic invariants $p_i$, then $\{P=1\}/W=\{\bar P=1\}\subset\C^n$. By Proposition 9.2 below the number of the spheres is $\prod_i(mh+2-d_i)/d_i=\prod_i((m-1)h+d_i)/d_i$, where $d_i$ are the degrees and the equality holds because $d_i\mapsto h+2-d_i$ permutes them. This is the number of the $(m-1)$-clusters  [Fomin and Reading 2005].
\end{remark}

HAND PROOF.
By the count of the library, `#(m-clusters) |W| = P(m h + 1)` with `P(t) = Σ_w t^(dim Fix w)`, and `P(t) = (-1)^n χ(-t)` for the characteristic polynomial `χ(t) = ∏ (t - d_i + 1)` of the arrangement. So
`P(k + 1) = ∏ (k + d_i)`. For `k = 0` this is `|W| = ∏ d_i`, and for `k = m h` it is `∏ (m h + d_i)`. Replace `m` by `m - 1`.

FIDELITY STATEMENT
`number_of_clusters`: `W` irreducible, `m ≥ 1`, any system of basic invariants with the degrees `d_i`: `#(m-clusters) ∏ d_i = ∏ (m h + d_i)`. `number_of_lower_clusters`: for `m ≥ 2` the number of the `(m-1)`-clusters is
`∏ ((m-1)h + d_i)/d_i`. This is PROVED here; the text cites it from Fomin and Reading. An `m`-cluster is a face with `n` labels (`P1OF.IsCl`). The invariants are real polynomials on `V` (`PaperII.BasicInvariants`).
In the second theorem `d_i > 0` is a hypothesis; it holds for basic invariants.

READER VERDICTS

* `number_of_clusters`: SAME as the printed statement 9.1: supporting: `number_of_lower_clusters` at the level m instead of m-1, m >= 1, with the denominators cleared. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `number_of_lower_clusters`: SAME as the printed statement 9.1: the number of the (m-1)-clusters is the second product, m >= 2; a cluster is counted as a face with n labels, as in the print. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.ClusterCount
open F1 F16 FUSS P1OF
open Finset
open private exists_mobius from Library.MilnorLevels.MobiusExists

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **Remark 9.1, the number of the clusters**: `#(m-clusters) ∏ d_i = ∏ (m h + d_i)` for each `m ≥ 1` -/
theorem number_of_clusters (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (f : PaperII.BasicInvariants cs) :
    ({C : Finset ((B →₀ ℝ) × ℕ) | IsCl χ m C}.ncard : ℚ) * ∏ i, (f.degree i : ℚ) = ∏ i, ((m : ℚ) * χ.order + f.degree i) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨μ, hμ⟩ := exists_mobius cs
  have fac := ((PaperII.theorem2c B W M cs χ hM μ hμ).2 f).1
  have htop := (show P2T1.IsFlat cs (⊤ : Submodule ℝ (B →₀ ℝ)) from ⟨∅, by simp, by simp⟩)
  have ev : ∀ x : ℤ, ((P2T1.chiX cs μ ⊤ x : ℤ) : ℂ) = ∏ i, ((x : ℂ) - f.degree i + 1) := by
    intro x
    rw [← (P2T1PF.unitProof_P2T1PF B W M cs χ hM μ hμ ⊤ htop).1 x, fac, Polynomial.eval_prod]
    simp
  have pn : ∀ g : Fin (Fintype.card B) → ℂ, ∏ i, (-(g i)) = (-1) ^ Fintype.card B * ∏ i, g i := by
    intro g
    rw [Finset.prod_neg]; simp
  have hs : ((-1 : ℂ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ k : ℕ, ((HXD1CNT.P cs ((k : ℤ) + 1) : ℤ) : ℂ) = ∏ i, ((k : ℂ) + f.degree i) := fun k => by
    have e := ev (-((k : ℤ) + 1))
    rw [HXD1CNT.chi_top cs hμ, neg_neg] at e
    have a : ∀ i, (((-((k : ℤ) + 1) : ℤ) : ℂ) - f.degree i + 1) = -((k : ℂ) + f.degree i) := fun i => by push_cast; ring
    simp only [a] at e
    rw [pn] at e
    push_cast at e
    have := congrArg (((-1 : ℂ) ^ Fintype.card B) * ·) e
    simp only [← mul_assoc, hs, one_mul] at this
    exact this
  have h3 : ((Fintype.card W : ℕ) : ℂ) = ∏ i, (f.degree i : ℂ) := by
    have := key 0
    simp only [Nat.cast_zero, zero_add] at this
    rw [← this]; simp [HXD1CNT.P]
  have ho : P2L2.hC (P1T51B.swapC χ) = χ.order := by
    have e : PRINTBR.coxC (P1T51B.swapC χ) = χ.prod true * χ.prod false ∨ PRINTBR.coxC (P1T51B.swapC χ) = χ.prod false * χ.prod true := by
      have s1 : (P1T51B.swapC χ).prod true = χ.prod false := by simp [F16.Bicolouring.prod, P1T51B.swapC]
      have s2 : (P1T51B.swapC χ).prod false = χ.prod true := by simp [F16.Bicolouring.prod, P1T51B.swapC]
      first
        | exact Or.inl (by rw [← s1, ← s2]; rfl)
        | exact Or.inr (by rw [← s1, ← s2]; rfl)
    show orderOf _ = orderOf _
    rcases e with e | e
    · rw [e]
    · rw [e, ← MulEquiv.orderOf_eq (MulAut.conj (χ.prod true)) (χ.prod false * χ.prod true)]
      congr 1; simp [MulAut.conj_apply, mul_assoc]
  have h1' := HXD1CNT.card_Fall cs (P1T51B.swapC χ) hM hm
  have h4 : ((({C : Finset ((B →₀ ℝ) × ℕ) | IsCl χ m C}.ncard : ℚ) * ∏ i, (f.degree i : ℚ) : ℚ) : ℂ) = ((∏ i, ((m : ℚ) * χ.order + f.degree i) : ℚ) : ℂ) := by
    push_cast
    rw [HXD1CNT.card_clusters hM χ hm, ← h3]
    have h5 := key (m * χ.order)
    push_cast at h5
    rw [← h5, ← ho]
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) h1'
  exact_mod_cast h4

/-- the degrees are positive and `|W| = ∏ d_i`; so for `m ≥ 2` the number of the `(m-1)`-clusters is `∏ ((m-1)h + d_i)/d_i` -/
theorem number_of_lower_clusters (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) (f : PaperII.BasicInvariants cs) (hf : ∀ i, 0 < f.degree i) :
    ({C : Finset ((B →₀ ℝ) × ℕ) | IsCl χ (m - 1) C}.ncard : ℚ) = ∏ i, (((m : ℚ) - 1) * χ.order + f.degree i) / f.degree i := by
  have h := number_of_clusters hM χ (m := m - 1) (by omega) f
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h
  rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.2 fun i _ => by have := hf i; positivity), h]
end MilnorFibres.ClusterCount
end
