/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.SphereQuotient
import MilnorFibres.ShortProofs.ShapesOfSThree
import Library.MilnorLevels.KeptFacets

/-!
# Example 10.4: the space `M_0(P)` is the quotient by `S_3` of the sphere without the 8 zeros

PRINTED TEXT. "Let $W=\mathfrak S_3$ and $m=2$ as in Example 1.3. Then $n=2$, $-1\notin W$ and $D=8$. By Theorem 10.1 there is a $4$-polytope $P$ with exactly $48$ automorphisms, $\Aut(P)\cong\mathfrak S_3\times\mu_8$, whose shape space $\M(P)$ is the surface of genus $21$ with $8$ punctures, up to homeomorphism. [...]
The space $\M_0(P)$ is an open annulus: with the coordinate $t$ of Example 1.3 it is the quotient by $\mathfrak S_3$ of the sphere without the $8$ zeros of the form, which are two orbits, and the quotient of the sphere is a sphere."

HAND PROOF. By Theorem 10.1 with `d = 4` there are a polytope `P`, an isomorphism of `G = W × μ_8` with `Aut(P)` and, for the good form `Q0` of Example 1.3, an equivariant homeomorphism `Θ : M(P) → {Q0 = 1}`, which induces a homeomorphism of `M_0(P)` with `{Q0 = 1}/G`. The map `z ↦ t = z_1/z_2` identifies `{Q0 = 1}/μ_8`
with the sphere without the 8 zeros, and it is equivariant for `W`. So it identifies `{Q0 = 1}/G` with the quotient of the punctured sphere by `W`. The composite takes the class of a realization `w` to the orbit of the number `t` of the point `Θ[w]`. The quotient of the punctured sphere is an open annulus. The order of `Aut(P)` is `|W| · 8 = 48`.

FIDELITY. `W` is any group with a Coxeter system with two nodes `a`, `b` and `M a b = 3`, so `W ≅ S_3`. `combAut v` is the group of the automorphisms of the face lattice of the polytope with the vertex list `v`; `Cls v` is `M(P)`, `Cls0 v` is `M_0(P)`, `cl w` and `cl0 w` are the classes of a realization `w`. `T hB hab z` is the pair `(z_1, z_2)`,
`Zer` the set of the 8 zeros in `ℂ ∪ {∞}`, `SQ hB hab cs Zerᶜ` the quotient by `W` of the sphere without `Zer`, `Ann` the open annulus. One theorem now has the polytope, its 48 automorphisms and the homeomorphism of `M_0(P)` itself with this quotient, given by the coordinate `t`. That the zeros are two orbits and that the quotient of the sphere is a sphere
is `MilnorFibres.SphereQuotient.annulus_over_sphere`, for the same objects.

Reader verdict:
- `MilnorFibres.ShapeQuotientSphere.shape_quotient`: WEAKER, the printed statement 10.4: Gives the 4-polytope, 48 automorphisms, M(P) = the fibre, M_0(P) = open annulus with coordinate t. Missing: genus 21 and 8 punctures, the whole second paragraph (the six subgroups, 8 fixed points, the 5-polytope with 16 automorphisms and 8 classes).
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.ShapeQuotientSphere
open F1 F16 CLFOLDOPP MilnorFibres.TypeATwo MilnorFibres.SphereQuotient
open RankTwoQuotient (Zer)
open PT4.G (Cls Cls0 cl cl0)
open PU6 (IsPolytope)
open PT4.Grp (combAut)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {a b : B}

theorem at_eight (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W) (h3 : M a b = 3) {D : ℕ} (hD : D = 8) (N : ℕ)
    (h : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : MILROT.GG cs D ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q), ∃ (Θ : Cls v ≃ₜ hQ.Lev) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb (MILROT.GG cs D) hQ.Lev),
        (∀ (g : MILROT.GG cs D) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w))) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : MILROT.GG cs 8 ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧
      ∃ (Θ : Cls v ≃ₜ (good_Q0 (cs := cs) hB hab h3).Lev) (E : Cls0 v ≃ₜ SQ hB hab cs Zerᶜ),
        (∀ (g : MILROT.GG cs 8) (c : Cls v), Θ (s g • c) = g • Θ c) ∧
        ∀ w : PT4.G.Real v, ∃ t : ↥(Zerᶜ : Set (OnePoint ℂ)), t.1 = (((T hB hab (Θ (cl w)).1).1 / (T hB hab (Θ (cl w)).1).2 : ℂ) : OnePoint ℂ) ∧ E (cl0 w) = Quot.mk _ t := by
  subst hD
  obtain ⟨V, fV, v, s, h1, h2, h4⟩ := h
  obtain ⟨Θ, Θ₀, k1, k2⟩ := h4 _ (good_Q0 (cs := cs) hB hab h3)
  obtain ⟨-, -, -, ⟨E, hE⟩, -⟩ := annulus_over_sphere hB hab cs h3
  refine ⟨V, fV, v, s, h1, h2, Θ, Θ₀.trans E, k1, fun w => ?_⟩
  obtain ⟨t, t1, t2⟩ := hE (Θ (cl w))
  exact ⟨t, t1, by rw [Homeomorph.trans_apply, k2, t2]⟩

/-- **Example 10.4, the space `M_0(P)`.** Hand proof and fidelity: the head of the file. -/
theorem shape_quotient (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W) (χ : Bicolouring cs) (h3 : M a b = 3) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : MILROT.GG cs 8 ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (combAut v) = 48 ∧
      -- `M(P)` is the Milnor fibre of the form `Q0` of Example 1.3, and `M_0(P)` the quotient by `W` of the sphere without the 8 zeros, by `t = z_1/z_2`
      (∃ (Θ : Cls v ≃ₜ (good_Q0 (cs := cs) hB hab h3).Lev) (E : Cls0 v ≃ₜ SQ hB hab cs Zerᶜ),
        (∀ (g : MILROT.GG cs 8) (c : Cls v), Θ (s g • c) = g • Θ c) ∧
        ∀ w : PT4.G.Real v, ∃ t : ↥(Zerᶜ : Set (OnePoint ℂ)), t.1 = (((T hB hab (Θ (cl w)).1).1 / (T hB hab (Θ (cl w)).1).2 : ℂ) : OnePoint ℂ) ∧ E (cl0 w) = Quot.mk _ t) ∧
      -- so `M_0(P)` is an open annulus
      Nonempty (Cls0 v ≃ₜ Ann) := by
  have hcard : Fintype.card B = 2 := by rw [← Finset.card_univ, univ_ab hB hab, Finset.card_pair hab]
  have hD : 2 * χ.order + 2 = 8 := by rw [a2_order cs χ hB h3]
  obtain ⟨V, fV, v, s, h1, h2, Θ, E, k1, k2⟩ := at_eight hB hab cs h3 hD N (CONN.all_levels B W M cs (a2_irr hB h3) χ 2 (by norm_num) le_rfl (Or.inr ⟨no_minus hB hab cs h3, by omega⟩) N)
  refine ⟨V, fV, v, s, h1, h2, ?_, ⟨Θ, E, k1, k2⟩, ⟨E.trans (annulus_over_sphere hB hab cs h3).2.2.2.2.some⟩⟩
  rw [← Nat.card_congr s.toEquiv]
  show Nat.card (W × rootsOfUnity 8 ℂ) = 48
  rw [Nat.card_prod, card_W hB hab cs h3, HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ 8]
end MilnorFibres.ShapeQuotientSphere
end
#print axioms MilnorFibres.ShapeQuotientSphere.shape_quotient
