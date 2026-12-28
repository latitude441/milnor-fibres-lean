/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.FanFacts

/-!
# Fact (F3) of Appendix A: each facet has the description that the fact uses

PRINTED TEXT (F3). "Let $b$ be a lift of an $m$-label of an $m$-cluster $C$, and let $N$ be the set of the other $m$-labels of $C$. There is a \emph{next complement} $b_1$ of $N$ with $t_b<t_{b_1}\le t_b+h$ such that $N$ and $b_1$ form an $m$-cluster, no other complement of $N$ has a time in $[t_b,t_{b_1})$, and [the relation (next)]". The rest of the fact
speaks of a facet `A` over `C` and of the vectors `y_a` of its vertices.

HAND PROOF. A facet of the complex is, by definition, the set of the classes `[b; u l_b]` for one `u ∈ W` and the lifts `b` of one `m`-cluster `C` in a window of length `D`. Put `y_b = u l_b` for these lifts, and extend `y` to all lifts by the rule `y_(sh b) = (-1)^m y_b`. In each other window the vectors are `u' l_b` with another element `u'`, because
`l_(sh b) = ± γ l_b`-type rules move the window by one element. So `A` is the set of the classes `[b; y_b]`. Conversely each such set is a facet. The next complement `b₁` exists and is unique by (F3), and it gives the facet `E` on the other side.

FIDELITY. `Fcs χ st m` is the set of the facets, `Fct χ st m C y f A` the description: `C` is an `m`-cluster (all lifts), `A` is the set of the classes of `(b, y b)`, `y` changes by `(-1)^m` under the shift, and in the window from `s` the vectors are `f(s) l_b`. The theorem `described` says that a set is a facet if and only if it has a description. `next_facet` is then
(F3) with "each facet `A`" in place of "each set `A` with a description"; `PLZ5.next_complement` is the same fact for a set with a description. The other clauses are those of `PLZ5.next_complement`.

Reader verdicts:
- `MilnorFibres.FacetDescriptions.next_facet`: STRONGER, A.2 (F3): Next complement, the bound h, the relation and the new vector as printed; also uniqueness and that the two facets are linked.
- `MilnorFibres.FacetDescriptions.described`: SAME, Section 2.2, the independence of the window s: This is the printed sentence "does not depend on the choice of s".
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FacetDescriptions
open F1 F16 FUSSPL VIII11M FIVEFLIPS PLZ5
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- a set is a facet if and only if it has a description over an `m`-cluster -/
theorem described (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) :
    A ∈ Fcs χ st m ↔ ∃ C y f, Fct χ st m C y f A :=
  ⟨fun hA => fcs_ex hM χ hm hst hA, fun ⟨_, _, _, h⟩ => fct_mem χ hM hm hst h⟩

/-- **(F3) for each facet.** Hand proof and fidelity: the head of the file. -/
theorem next_facet (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : A ∈ Fcs χ st m) :
    ∃ C y f, Fct χ st m C y f A ∧ ∀ b ∈ C, ∃ b₁, NextCompl χ st m (Rem χ st m C b) b b₁ ∧ (∀ b', NextCompl χ st m (Rem χ st m C b) b b' → b' = b₁) ∧ ∃ c, ExRel χ (Rem χ st m C b) b b₁ c ∧
      ∃ y₁ f₁, ∃ E ∈ Fcs χ st m, Fct χ st m (Add χ st m (Rem χ st m C b) b₁) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m C b, y₁ e = y e) ∧ y₁ b₁ = (c.sum fun e r => r • y e) - y b ∧
        E = (A \ {cl χ st m b (y b)}) ∪ {cl χ st m b₁ (y₁ b₁)} ∧ E ≠ A ∧ Linked χ st m A E := by
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ (by omega) hst hA
  refine ⟨C, y, f, h, fun b hb => ?_⟩
  obtain ⟨⟨b₁, n1, n2⟩, -, k⟩ := next_complement cs hM χ m hm2 st hst C h.clu b hb
  obtain ⟨c, c1, -, c3⟩ := k b₁ n1
  obtain ⟨y₁, f₁, E, e1, e2, e3, -, e5, e6, e7, -⟩ := c3 y f A h
  exact ⟨b₁, n1, n2, c, c1, y₁, f₁, E, fct_mem χ hM (by omega) hst e1, e1, e2, e3, e5, e6, e7⟩
end MilnorFibres.FacetDescriptions
end
#print axioms MilnorFibres.FacetDescriptions.described
#print axioms MilnorFibres.FacetDescriptions.next_facet
