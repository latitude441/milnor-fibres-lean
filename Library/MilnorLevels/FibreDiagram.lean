/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FixedSetDiagram
public import Library.MilnorLevels.ShapeFibres

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: the text after Theorem 10.2 (`CONN.fibre_diagram`).

HAND PROOF

The text after Theorem 10.2. The group `W × μ_D` acts by isometries without reflections in each dimension above `d_1`, as in the proof of Theorem 10.1. So Theorem 10.2 (`CONN.nodes`) applies to each polytope `P` with an isomorphism `W × μ_D → Aut(P)`. An equivariant homotopy equivalence restricts to the fixed sets, so `M(P_K)`, which is homeomorphic to `M(P)^K`, is homotopy equivalent to the fixed set of `K` in each space that is equivariantly homotopy equivalent to `M(P)`.

FIDELITY STATEMENT

* `CONN.fibre_diagram` (the text after Theorem 10.2). `cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `q` is any polytope of dimension `d_1 ≥ 4` with an isomorphism `s₁ : W × μ_D → Aut(q)`, and `X` is any space with an action that is `W × μ_D`-homotopy equivalent to `M(q)`. By Theorem 10.1 the Milnor fibre and, for `m ≥ 2`, the complex are such spaces. `Sb`, `Nod` and `Fcs` are explained in `FixedSetDiagram.lean`.
  AI reader verdict: WEAKER, the text after Theorem 10.2: The homotopy equivalence with the fixed complex is there. Missing in the statement: M(P_H) is homeomorphic to {Q=1}^H; this follows from the embedding in this theorem and the homeomorphism of Theorem 10.1. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open F1 F16

open Module

open PT4.G (Cls Cls0 cl cl0)

open PU6 (IsPolytope)

open PT4.Syd (Ed IsMirror)

open PT4.Grp (combAut)

namespace CONN

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (D : ℕ)

theorem fibre_diagram [Nonempty B] (hD : D ≠ 0) {d₁ : ℕ} (hd : 4 ≤ d₁) (hdim : DimOK cs d₁) {I : Type} [Finite I] {q : I → Fin d₁ → ℝ} (hq : IsPolytope q) (s₁ : MILROT.GG cs D ≃* combAut q) (N : ℕ) :
    ∃ x : ∀ K : Sb q, Nod N K, (∀ K, Nonempty (Fcs N K (fun H _ => x H) (x K))) ∧
      ∀ (X : Type) [TopologicalSpace X] [MulAction (MILROT.GG cs D) X], (letI := viaS s₁; N3REC.GEquiv (MILROT.GG cs D) X (Cls q)) →
        ∀ K : Sb q, Nonempty (ContinuousMap.HomotopyEquiv (Cls (x K).v) {y : X // ∀ h : MILROT.GG cs D, s₁ h ∈ K.1 → h • y = y}) := by
  haveI : NeZero D := ⟨hD⟩
  obtain ⟨x, hx⟩ := nodes N (by omega) hq fun d hd' => by
    obtain ⟨r, hr, hm⟩ := embed cs D (d := d) (by rcases hdim with h | ⟨h, h'⟩; exacts [Or.inl (by omega), Or.inr ⟨h, by omega⟩])
    exact ⟨r.comp s₁.symm.toMonoidHom, hr.comp s₁.symm.injective, fun g => hm _⟩
  refine ⟨x, hx, fun X _ _ hX K => ?_⟩
  letI := viaS s₁
  let H : Subgroup (MILROT.GG cs D) := K.1.comap s₁.toMonoidHom
  obtain ⟨u⟩ := hX.symm.fxe H
  have hr' : Set.range (x K).res = {c | ∀ h ∈ H, s₁ h • c = c} := by
    rw [(x K).rng]; ext c
    exact ⟨fun h g hg => h _ hg, fun h g hg => by
      have := h (s₁.symm g) (show s₁ (s₁.symm g) ∈ K.1 by rwa [MulEquiv.apply_symm_apply])
      rwa [MulEquiv.apply_symm_apply] at this⟩
  let E : Cls (x K).v ≃ₜ {c : Cls q // ∀ h ∈ H, h • c = c} := (x K).ce.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')
  exact ⟨E.toHomotopyEquiv.trans u⟩

end CONN

end
