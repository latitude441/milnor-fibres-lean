/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Solution
public import AuditExtra.AllGroups

@[expose] public section

noncomputable section

/-! The proofs of the statements of `Challenge.lean`. The definitions are those of `AuditExtra/Challenge.lean`, which are the same as in `Challenge.lean`. -/

namespace Palomar

open MilnorFibres.Challenge MvPolynomial

/-- **Theorem 1.1 (Comparison).** Let `W` be a finite irreducible real reflection group with a two-colouring of its diagram, let `m ≥ 2` and `D = mh + 2`. (1) There is a
good form of degree `D`: a `W`-invariant homogeneous polynomial on `V_ℂ` whose only critical point is `0`. (2) The rotation `R` and `W` define an action of `W × μ_D` on
the complex `CPF^(m)(W)` of cluster parking functions. Let `Q` be any good form, and let `e^(2πi/D)` act on the complex as `R` or as `R⁻¹`. Then the realization of
`CPF^(m)(W)` and the Milnor fibre `{Q = 1}` are `W × μ_D`-homotopy equivalent: there are equivariant maps in both directions whose compositions are homotopic to the
identities through equivariant maps. -/
theorem theorem_1_1 :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (S : Setting cs)
    (m : ℕ), 2 ≤ m →
    (∃ P, S.IsGoodForm m P) ∧
    S.RotationActs m ∧
    ∀ Q, S.IsGoodForm m Q → ∀ z, z = S.rootD m ∨ z = (S.rootD m)⁻¹ →
      EquivariantlyHomotopyEquivalent S.onComplex (S.onSpace z) (S.realization m) (Setting.fibre Q) := MilnorFibres.AuditSolution.theorem_1_1

/-- **Theorem 1.1, the sentence in brackets.** The diagram of a finite irreducible real reflection group has a two-colouring. This is a standard fact (the diagram is a
tree); it shows that the colouring which the theorems take as given exists. -/
theorem theorem_1_1_colouring :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (_ : CoxeterSystem M W),
    (diagram M).Connected → ∃ colour : ι → ZMod 2, ∀ i j, (diagram M).Adj i j → colour i ≠ colour j := MilnorFibres.AuditSolution.theorem_1_1_colouring

/-- **The data exist.** For a finite `W` with a connected diagram there are data `Setting`, with the geometric representation as the action. So Theorems 1.1 and 1.2 are about
every finite irreducible real reflection group. This is a standard fact and has no number in the paper. -/
theorem setting_exists :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W),
    (diagram M).Connected → Nonempty (Setting cs) := fun _ _ _ _ _ _ _ cs h => AuditExtra.AllGroups.setting_exists cs h

/-- **Theorem 1.2 (Even levels).** Let `W` be as in Theorem 1.1, and let `m ≥ 2` be even. There is a `W`-equivariant polynomial map `q : V_ℂ → V_ℂ`, homogeneous of degree
`D/2`, real on `V` and zero only at `0`, with the following properties. (1) `P(x) = ⟨q(x), q(x)⟩` is a good form of degree `D`. (2) The set `Z = {x : q(x) ∈ V, P(x) =
1}`, the inverse image of the unit sphere of `V` under `q`, is a strong deformation retract of `{P = 1}` by a homotopy that commutes with `W × Dih`. (3) `Z` is `W ×
Dih`-homeomorphic to the realization of `CPF^(m)(W)`, where `e^(2πi/D)` acts as `R` and complex conjugation as `S_1`; the statement includes that `W`, `R` and `S_1`
satisfy the relations of `W × Dih` on the vertices. In particular the realization and `{P = 1}` are `W × Dih`-homotopy equivalent. -/
theorem theorem_1_2 :
  ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Group W] [Finite W] (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (S : Setting cs)
    (m : ℕ), 2 ≤ m → Even m →
    ∃ q : ι → MvPolynomial ι ℂ,
      (∀ w x, value q (S.act w x) = S.act w (value q x)) ∧
      (∃ e, 2 * e = S.D m ∧ ∀ i, (q i).IsHomogeneous e) ∧
      (∀ x, IsReal x → IsReal (value q x)) ∧
      (∀ x, value q x = 0 ↔ x = 0) ∧
      S.IsGoodForm m (S.square q) ∧
      S.DihedralActs m ∧
      EquivariantStrongDeformationRetract (S.onSpaceDih m) {x | IsReal (value q x) ∧ eval x (S.square q) = 1}
        (Setting.fibre (S.square q)) ∧
      EquivariantlyHomeomorphic (S.onSpaceDih m) S.onComplexDih {x | IsReal (value q x) ∧ eval x (S.square q) = 1}
        (S.realization m) ∧
      EquivariantlyHomotopyEquivalent S.onComplexDih (S.onSpaceDih m) (S.realization m) (Setting.fibre (S.square q)) := MilnorFibres.AuditSolution.theorem_1_2

end Palomar
