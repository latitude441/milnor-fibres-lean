/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.MinorEx
public import Library.MilnorSteps.OddLevelAll
public import Library.MilnorSteps.LocalClasses

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 7.1.

HAND PROOF

Theorem 7.1. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

The condition of Lemma 7.2 holds for $s=1$, see Section 7.1, and for $s=2$ by Lemmas 7.6 and 7.7. Let $H$ be closed with $s\ge3$, and take $F$ and $x$ from Proposition 7.15. The form $F|_E$ is invariant under $\Gamma$, because $F$ has the degree $D$ and is invariant under $W$. The line $\C x$ is free. So $H_{s-1}(Y_E;\Z)$ has a direct summand isomorphic to $(\Z\Gamma)^2$ by Proposition 7.11, and the condition holds by Proposition 7.10. So $|\Delta|$ and $\{f=1\}$ are $G$-homotopy equivalent, where $e^{2\pi\ii/D}$ acts as $R$. We apply this to the good form $x\mapsto\overline{f(\overline x)}$ and get the claim for $R^{-1}$, as in the proof of Theorem 4.1.

The Lean proof has the same main steps.

FIDELITY STATEMENT

* `PLUF.odd_level` (Theorem 7.1). `PLZ1M.main_thm` is for each `m ≥ 2` and both actions, by `R` and by `R⁻¹`; it says also that a good form exists. It contains the printed theorem. Its proof for odd `m` is another one than the print: it goes by the types of `W`. `PLUF.odd_level` is proved along the printed proof, without the list of types; it is for odd `m ≥ 3` and the action by `R`. The case `R⁻¹` follows for the form `x ↦ conj f(conj x)`, as in the text. The complex is the library model: its vertices are the coloured almost positive roots.
  AI reader verdict: WEAKER than the printed statement 1.1: Missing: even m, the sign R^{-1}, the existence of a good form. WEAKER than the printed statement 7.1: Missing: the sign R^{-1}. The action by R is complete. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex Fr1G3

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- **the summand `(ℤΓ)²` in the middle homology of the fixed set of `{f = 1}`, for every closed `H` with `dim E_H ≥ 3`** -/
theorem summand_all (hI : IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hH : Cl H) (hs : 3 ≤ ds H) : PLZ4.TwoFree (MonoidAlgebra ℤ (Nq H)) (PLUNI.KY f H) := by
  obtain ⟨F, x0, iF, hF, free, hA3, h0⟩ := form_EH hI hm ho hL hf nd H hs
  exact PLTOP.summand_of_a3 hL hf nd H hH iF hF free hA3 (p := rs H f) (fun g y => iv_eq (rs H f) g y) (rs_pol H hf) h0

/-- **the odd level**: for every finite irreducible Coxeter group and every odd `m ≥ 3` the complex is equivariantly homotopy equivalent to `{f = 1}` -/
theorem odd_level (hA : IsFull A) (hI : IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) : GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) :=
  odd_level_all A hA hI hm ho hL hf nd fun H hH hs => summand_all hI hm ho hL hf nd H hH hs

end PLUF

end
