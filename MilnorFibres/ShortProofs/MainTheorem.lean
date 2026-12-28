/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.MainLevels

/-!
# Theorem 1.1: the complex is equivariantly homotopy equivalent to the Milnor fibre of each good form

From the paper on parking complexes and Milnor fibres of reflection groups. Let `W` be a finite irreducible real reflection group with a two-colouring of its diagram, let `m ≥ 2` and `D = mh + 2`. (1) There is a good form of degree `D`. (2) Let `Q` be a good form, and let `e^{2πi/D}` act on `CPF^(m)(W)` as `R` or as `R⁻¹`. Then
`|CPF^(m)(W)|` and `{Q = 1}` are `W × μ_D`-homotopy equivalent.

HAND PROOF. (1) is Theorem 5.1.
(2) Even `m`. The flat map `q` of Theorem 1.2 gives the form `P = ⟨q, q⟩`, which is good and is positive on the period cone `K`. The period map gives a `W × μ_D`-homotopy equivalence of the complex with `K`, and `x ↦ P(x)^(-1/D) x` one of `K` with `{P = 1}`: on the fixed space of each subgroup both sides are wedges of the same number of spheres
of the same dimension, and `K` is a retract of `{Re P > 0}`. A linear pencil joins `P` to each other good form through good forms outside finitely many parameters, so the two levels are equivariantly homeomorphic. The conjugate form gives the other sign.
Odd `m ≥ 3`. By the equivariant obstruction theory it is sufficient to map, for each closed subgroup `H`, the homology of the fixed set `|CPF^(m)(W)|^H` isomorphically to that of `{P = 1}^H` as modules over the group ring of the group that acts there, step by step. In the lowest dimensions this is a calculation with planes and with the graph of the
fixed set. In the higher dimensions one has an isomorphism after the addition of free modules, and two free summands in the homology of the Milnor fibre or of the complex make it possible to cancel them. The free summands come from a good form that is `0` on two free orbits of lines, or from two spheres in the complex with free facets whose translates do
not meet. This part goes by the types of the classification.

FIDELITY. `W` is given as a finite irreducible Coxeter group with its simple generators; `V_ℂ = B → ℂ` in the coordinates of the simple roots; `h = χ.order` is the order of the product of the two colour classes. `IsGood` is Definition 2.4, `hQ.Lev` is `{Q = 1}`. `VT χ m` is the set of the vertices of the complex: the coloured almost positive roots with a
point in each class. `IsRot χ m s a` says that the action `a` of `W × μ_D` on the vertices is the action of `W` on the points, that `e^{2πi/D}` acts as the library rotation (`s = true`) or as its inverse (`s = false`), and that faces go to faces. The library rotation is `R⁻¹` of the paper, and the statement has both signs. An action with `IsRot` exists for
both signs, and it is unique, so the statement is for each such action. `CpfEquiv` is an equivariant homotopy equivalence with the geometric realization. There is no hypothesis and no cited theorem. The proof for odd `m` is by types; in the exceptional types it does not follow the proof of the paper in each step. The statement has no difference from the paper.

READER VERDICTS

* `main`: SAME as the printed statement 1.1: Existence of a good form, and for each good form and both signs of the rotation a W x mu_D-homotopy equivalence, m >= 2; no hypothesis beyond the printed ones. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.MainTheorem
open F1 F16

/-- **Theorem 1.1.** Hand proof and fidelity: the head of the file. -/
theorem main {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    -- (1) a good form of degree `D = mh + 2` exists
    (∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    -- `W × μ_D` acts on the complex with `e^{2πi/D}` as `R` or as `R⁻¹`
    (∀ s : Bool, ∃ a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m), MILROT.IsRot χ m s a) ∧
    -- (2) for each good form and each of the two signs the complex and `{Q = 1}` are equivariantly homotopy equivalent
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev := by
  obtain ⟨h1, h2⟩ := PLZ1M.main_thm B W M cs hM χ m hm
  refine ⟨h1, fun s => ?_, fun Q hQ s a h => ?_⟩
  · obtain ⟨Q, hQ⟩ := h1
    obtain ⟨a, h, -⟩ := h2 Q hQ s
    exact ⟨a, h⟩
  · obtain ⟨a', h', e⟩ := h2 Q hQ s
    have : a = a' := MulAction.ext (funext fun g => funext fun v => MILROT.IsRot.unique hM χ hm h h' g v)
    subst this; exact e
end MilnorFibres.MainTheorem
end
#print axioms MilnorFibres.MainTheorem.main
