/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RowsAll
public import Library.MilnorTools.RootSign

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 7.1.

HAND PROOF

Theorem 7.1. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

The condition of Lemma 7.2 holds for $s=1$, see Section 7.1, and for $s=2$ by Lemmas 7.6 and 7.7. Let $H$ be closed with $s\ge3$, and take $F$ and $x$ from Proposition 7.15. The form $F|_E$ is invariant under $\Gamma$, because $F$ has the degree $D$ and is invariant under $W$. The line $\C x$ is free. So $H_{s-1}(Y_E;\Z)$ has a direct summand isomorphic to $(\Z\Gamma)^2$ by Proposition 7.11, and the condition holds by Proposition 7.10. So $|\Delta|$ and $\{f=1\}$ are $G$-homotopy equivalent, where $e^{2\pi\ii/D}$ acts as $R$. We apply this to the good form $x\mapsto\overline{f(\overline x)}$ and get the claim for $R^{-1}$, as in the proof of Theorem 4.1.

The Lean proof is not this one for `PLZ1M.main_thm` at odd levels: there it goes by the types of `W`.

FIDELITY STATEMENT

* `PLZ1M.main_thm` (Theorem 7.1). `PLZ1M.main_thm` is for each `m ≥ 2` and both actions, by `R` and by `R⁻¹`; it says also that a good form exists. It contains the printed theorem. Its proof for odd `m` is another one than the print: it goes by the types of `W`. `PLUF.odd_level` is proved along the printed proof, without the list of types; it is for odd `m ≥ 3` and the action by `R`. The case `R⁻¹` follows for the form `x ↦ conj f(conj x)`, as in the text. The complex is the library model: its vertices are the coloured almost positive roots.
  AI reader verdict: STRONGER than the printed statement 7.1: All of 7.1, and also even m and the existence of a good form. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

namespace PLZ1M

open F1 F16

def UNIT_MAIN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
      (∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
        ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev

theorem main_thm : UNIT_MAIN := by
  intro B W _ _ M _ _ cs hM χ m hm
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h0, h1, -⟩ := unitProof_EVENFREE B W M cs hM χ m he hm
    exact ⟨h0, h1⟩
  · exact OddJoin.unitProof_JOINODD_all B W M cs hM χ m ho (by obtain ⟨k, rfl⟩ := ho; omega)

end PLZ1M

end
