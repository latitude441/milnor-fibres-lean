/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.CellCount
public import MilnorFibres.ShortProofs.RankTwoComplex
public import MilnorFibres.ShortProofs.RankTwoEven

@[expose] public section

/-!
# Section 11, item (7): the two counts for `S_3` and `m = 2`

PRINTED TEXT (Section 11, item (7)): "Already for $r=1$ these inverse images are in general smaller than the faces of the complex: for $\mathfrak S_3$ and $m=2$ they give $48$ vertices and $96$ edges on the graph $Z_1$, and $\CPF^{(2)}(\mathfrak S_3)$ has $24$ and $72$."

HAND PROOF. For `W = S_3` the space `V_ℂ` has coordinates `(z_1, z_2)` in which `V` is `z_2 = conj z_1`, the simple reflections are `(z_1, z_2) ↦ (z_2, z_1)` and `(ξ z_2, ξ⁻¹ z_1)`, `ξ³ = 1`, and the explicit map `q` of Section 6 is a map `q` of Theorem 1.2 for `m = 2` (`RankTwoEven.even_picture`). So `Z_1 = {z : q(z) ∈ S(V)}` is the set of the module CellCount. The three mirrors cut the circle `S(V)` into `6` points and `6` open arcs. The equation `q(z) = w` has `8` solutions for `w` on a mirror and `16` for the other `w`, and over each open arc the solutions form `16` disjoint arcs (`CellCount.cells`). So there are `6 · 8 = 48` points and `6 · 16 = 96` arcs. The complex has `24` vertices and `72` facets with two vertices each (`RankTwoComplex.complex_graph`).

NO CITED THEOREM.

FIDELITY. `hB` and `h3` say that `M` is the matrix of `S_3`. `Properties cs χ 2 p` is the list of the properties of the map `q` in Theorem 1.2 for `m = 2`; `p` is one such map. By `MilnorFibres.RankTwoFlat.flat_eq` each map `q` with the properties of Proposition 6.1 is, in such coordinates, a real multiple of the explicit map; as `q` is homogeneous, another multiple only rescales `Z_1`. `counts` states: `E` maps `V` to `{z_2 = conj z_1}` and the simple reflections to the two formulas; `Z_1`, defined with `p`, is the set `{q ∈ S(V)}` of CellCount; the cells of `S(V)` are the six points `pt j` and the six arcs `pt (j + s)`, `0 < s < 1`; the inverse image of the six points has `48` elements; the inverse image of each arc is homeomorphic to `Fin 16 × (0, 1)` over the arc, so it consists of `16` arcs that `q` maps homeomorphically to it; the complex has `24` vertices, `72` facets and each facet has two vertices. The counts `24` and `72` are of one finite complex, written out in the module RankTwoComplex and evaluated by the kernel there; the printed sentence is on this one example.

AI reader verdicts:
- `MilnorFibres.CountsForSThree.counts`: WEAKER than the sentence of Section 11, item (7). The four numbers agree. Missing: that the explicit map p is the map q of Proposition 6.1; only the properties of Theorem 1.2 are stated for it. The missing part is in `MilnorFibres.RankTwoFlat.flat_eq`: in the coordinates each map q of Proposition 6.1 is a real multiple of the explicit map.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.CountsForSThree
open F1 F16 CLFOLDOPP
open EvenLevels (Properties)
open MvPolynomial (eval)
open Set
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {a b : B}

theorem q_eq (z : ℂ × ℂ) : CellCount.q z = RankTwoQuotient.q z := by
  simp only [CellCount.q, RankTwoQuotient.q, mul_assoc]

/-- **Section 11, item (7), the counts for `S_3` and `m = 2`.** -/
theorem counts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) :
    ∃ (E : (B → ℂ) ≃L[ℂ] ℂ × ℂ) (p : B → MvPolynomial B ℂ) (ξ : ℂ),
      -- coordinates `(z_1, z_2)` on `V_ℂ`: `V` is `z_2 = conj z_1`, and the simple reflections are `(z_1, z_2) ↦ (ζ z_2, ζ⁻¹ z_1)` with `ζ = 1` and `ζ = ξ`, `ξ³ = 1`
      (∀ z, (∀ i, (z i).im = 0) ↔ (E z).2 = (starRingEnd ℂ) (E z).1) ∧
      (∀ z, E (LINEZ.gC cs (cs.simple a) z) = ((E z).2, (E z).1)) ∧ (ξ ^ 3 = 1 ∧ ∀ z, E (LINEZ.gC cs (cs.simple b) z) = (ξ * (E z).2, ξ⁻¹ * (E z).1)) ∧
      -- `p` is a map `q` of Theorem 1.2 for `W` and `m = 2`, and in the coordinates it is `CellCount.q`
      Properties cs χ 2 p ∧ (∀ z, E (fun i => eval z (p i)) = CellCount.q (E z)) ∧
      -- `Z_1`, the inverse image of the unit sphere `S(V)`, is the set of the `z` with `q(z) ∈ V` and `P(z) = ⟨q(z), q(z)⟩ = 1`
      (∀ z, (EvenLevels.RealAt p z ∧ eval z (EVMIL.sqQ M p) = 1) ↔ CellCount.q (E z) ∈ CellCount.SV) ∧
      -- the cells of `S(V)`: 6 points on mirrors and 6 open arcs
      (∀ w ∈ CellCount.SV, CellCount.OnMirror w ↔ ∃ j : Fin 6, w = CellCount.pt j) ∧ Function.Injective (fun j : Fin 6 => CellCount.pt j) ∧
      (∀ w ∈ CellCount.SV, ¬CellCount.OnMirror w → ∃! r : Fin 6 × Ioo (0 : ℝ) 1, w = CellCount.pt (r.1 + r.2)) ∧
      -- their inverse images: `48` points, and over each of the `6` arcs `16` open arcs; `6 · 16 = 96`
      {z | CellCount.q z ∈ CellCount.SV ∧ CellCount.OnMirror (CellCount.q z)}.ncard = 48 ∧
      (∀ j : Fin 6, ∃ φ : Fin 16 × Ioo (0 : ℝ) 1 ≃ₜ {z | ∃ s : Ioo (0 : ℝ) 1, CellCount.q z = CellCount.pt (j + s)}, ∀ r, CellCount.q (φ r) = CellCount.pt (j + r.2)) ∧
      6 * 16 = 96 ∧
      -- the complex `CPF^(2)(S_3)` has `24` vertices and `72` edges
      Nat.card RankTwoComplex.Vertex = 24 ∧ (RankTwoComplex.Facets 0).ncard = 72 ∧ ∀ A ∈ RankTwoComplex.Facets 0, A.ncard = 2 := by
  obtain ⟨E, p, ξ, h1, h2, ⟨h3', h4⟩, h5, h6, h7, -, -⟩ := RankTwoEven.even_picture cs χ hB h3
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := CellCount.cells
  obtain ⟨d1, -, d3, d4, -, -⟩ := RankTwoComplex.complex_graph
  refine ⟨E, p, ξ, h1, fun z => ?_, ⟨h3', h4⟩, h7, fun z => by rw [h5, q_eq], fun z => ?_, c1, c2, c3, c5, c6, by norm_num, d1, d3, d4⟩
  · rw [h2]; simp [RankTwoQuotient.refl]
  · rw [q_eq, h6, ← h5]
    change ((∀ i, (eval z (p i)).im = 0) ∧ _) ↔ _
    rw [h1 fun i => eval z (p i), h5]
    simp [CellCount.SV, RankTwoQuotient.P]
    exact fun _ => Iff.rfl
end MilnorFibres.CountsForSThree
end
