/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.OddLevels
import Library.MilnorSteps.MainLevels

/-!
# Theorem 1.1 at odd levels, without the classification, for both signs of the rotation

PRINTED TEXT (Theorem 1.1). "Let $W$ be a finite irreducible real reflection group with a two-colouring of its diagram (one exists, as the diagram is a tree), let $m\ge2$ and $D=mh+2$. (1) There is a good form of degree $D$. (2) Let $Q$ be a good form, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then
$|\CPF^{(m)}(W)|$ and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent." The introduction adds: "The argument for odd $m$ is the same for all groups, and it does not use their classification."

HAND PROOF. Let `m ≥ 3` be odd. Theorem 7.1 (`PLUF.odd_level`) gives, for the unitary model `E` of `V_ℂ` in which `(w, k)` acts as `exp(-2πi k/D) w` and for the action of `W × ℤ/D` on the vertices in which `(w, k)` is the `k`-th power of the library rotation times `w`, a `W × ℤ/D`-homotopy equivalence of the complex with
`{f = 1}`, for each good form `f`. The map `k ↦ exp(-2πi k/D)` is an isomorphism of `ℤ/D` with `μ_D`. So the equivalence is one of `W × μ_D`-spaces, for one sign of the rotation, for each good form. For the other sign let `Q` be a good form and `Q'(x) = conj Q(conj x)`. This is a good form, and `x ↦ conj x` is a homeomorphism of
`{Q = 1}` with `{Q' = 1}` that commutes with `W` and turns the multiplication by `ζ` into that by `ζ⁻¹`. So the equivalence for `Q'` gives the one for `Q` with the inverse rotation. Two actions with the properties of `IsRot` are equal, so the statement is for each such action. Even `m`: Theorem 1.2 with Lemma 2.6, also without the classification.

FIDELITY. The statement `uniform` is word for word that of `MilnorFibres.MainTheorem.main` (`m ≥ 2`, all good forms, both signs, the whole group `W × μ_D`). What is new is the proof: at odd `m` it goes through `PLUF.odd_level`. That the classification is not used is a fact about the proof term; it is tested on the compiled file by
the list of all constants on which the theorem depends. `odd_uniform` is the case of odd `m ≥ 3`. The print has no case `m = 1` in Theorem 1.1: Section 1.3 says "We assume `m ≥ 2`", and Remark 9.3 proves `m = 1` for `n ≤ 2` only.

Reader verdicts:
- `MilnorFibres.OddUniform.uniform`: SAME, the printed statement 1.1: m >= 2, a good form exists, every good form, both signs of the rotation; no hypothesis.
- `MilnorFibres.OddUniform.odd_uniform`: WEAKER, the printed statement 1.1: Missing: even m. Only odd m >= 3.
- `MilnorFibres.OddUniform.odd_uniform`: STRONGER, the printed statement 7.1: All of 7.1 (odd m >= 3, every good form, both signs), and a good form exists.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.OddUniform
open F1 F16

/-- **Theorem 1.1 at odd `m ≥ 3`**, by the uniform proof. Hand proof and fidelity: the head of the file. -/
theorem odd_uniform {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    (∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ s : Bool, ∃ a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m), MILROT.IsRot χ m s a) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev := by
  have hF : Fr1Oj.ODDEQFULL M := Fr1Oj.full_of hM fun W' _ _ cs' χ' m' hm' ho' A hA _ E _ _ _ _ _ L hL f _ hf nd => PLUF.odd_level A hA hM hm' ho' hL hf nd
  obtain ⟨h1, h2⟩ : OddJoin.OddAt cs χ m := OddJoin.bridge χ m hM hF hm ho
  refine ⟨h1, fun s => ?_, fun Q hQ s a h => ?_⟩
  · obtain ⟨Q, hQ⟩ := h1
    obtain ⟨a, h, -⟩ := h2 Q hQ s
    exact ⟨a, h⟩
  · obtain ⟨a', h', e⟩ := h2 Q hQ s
    have : a = a' := MulAction.ext (funext fun g => funext fun v => MILROT.IsRot.unique hM χ (by omega) h h' g v)
    subst this; exact e

/-- **Theorem 1.1**, each `m ≥ 2`, by a proof that does not use the classification. Hand proof and fidelity: the head of the file. -/
theorem uniform {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    (∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ s : Bool, ∃ a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m), MILROT.IsRot χ m s a) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h1, h2, -⟩ := unitProof_EVENFREE B W M cs hM χ m he hm
    refine ⟨h1, fun s => ?_, fun Q hQ s a h => ?_⟩
    · obtain ⟨Q, hQ⟩ := h1
      obtain ⟨a, h, -⟩ := h2 Q hQ s
      exact ⟨a, h⟩
    · obtain ⟨a', h', e⟩ := h2 Q hQ s
      have : a = a' := MulAction.ext (funext fun g => funext fun v => MILROT.IsRot.unique hM χ hm h h' g v)
      subst this; exact e
  · exact odd_uniform cs hM χ m (by obtain ⟨k, rfl⟩ := ho; omega) ho
end MilnorFibres.OddUniform
end
#print axioms MilnorFibres.OddUniform.odd_uniform
#print axioms MilnorFibres.OddUniform.uniform
