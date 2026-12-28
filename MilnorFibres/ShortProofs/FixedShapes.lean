/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.SmallDimensions
import Library.MilnorLevels.KeptFacets
import Library.MilnorSteps.MainLevels

/-!
# The text after Theorem 10.2: the shape spaces of the `P_H` are the fixed sets of the Milnor fibre

PRINTED TEXT (after Theorem 10.2). "Theorem 10.2 applies to the polytopes of Theorem 10.1 of dimension $d_0=d$. For them $\M(P_H)$ is homeomorphic to the set $\{Q=1\}^H$ of the fixed points of $H$ in the Milnor fibre, and for $m\ge2$ it is homotopy equivalent to $|\CPF^{(m)}(W)|^H$."

HAND PROOF. Let `P` be a polytope of Theorem 10.1 of dimension `d`, with the isomorphism `s : W × μ_D → Aut(P)`. The group `W × μ_D` embeds in `O(d)`, so Theorem 10.2 applies. Let `Θ : M(P) → {Q = 1}` be the equivariant homeomorphism of Theorem 10.1. The closed embedding `ρ_H : M(P_H) → M(P)` has the image `M(P)^H`, and `Θ` maps `M(P)^H` onto the set of the points of `{Q = 1}` that `s⁻¹(H)` fixes. So `Θ ρ_H` is a homeomorphism of `M(P_H)` onto this set. For `m ≥ 2` the fibre is `W × μ_D`-homotopy equivalent to the complex (Theorem 1.1), and an equivariant homotopy equivalence restricts to the fixed sets.

FIDELITY STATEMENT. `GG cs D` is `W × μ_D`, `D = mh + 2`. `Cls v` is `M(P)` for the polytope with the vertex list `v`, `combAut v` is `Aut(P)`. `DimOK cs d` is the condition on the dimension in Theorem 10.1. `Sb v` is the set `𝓗` of the subgroups `H ≠ 1` of `Aut(P)` with `M(P)^H ≠ ∅`, `Nod N (len) K` is a polytope `P_K` of dimension `d + ℓ(K)` with more than `N` vertices, with `s_K` and with the closed embedding `res = ρ_K`, and `Fcs` lists its marked faces: the conclusion of Theorem 10.2 as in `CONN.Small.marked_small`.
`fixed_shapes`: for `W` irreducible, `m ≥ 1`, `d ≥ 4` as in Theorem 10.1 there are a polytope `P` of dimension `d` as in Theorem 10.1 and polytopes `P_K` as in Theorem 10.2 for ALL `K` in `𝓗` such that: (1) for each good form `Q` and EACH equivariant homeomorphism `Θ` of `M(P)` with `{Q = 1}` the map `Θ ρ_K` is a homeomorphism of `M(P_K)` onto the set of the points of `{Q = 1}` that are fixed by the `g` with `s(g)` in `K`; (2) for `m ≥ 2` and both directions `b` of the rotation `M(P_K)` is homotopy equivalent to the fixed set of the same group in the complex `R (Kx χ m)`. No cited theorem.
Reader verdicts:
- `CONN.Small.fixed_shapes`: SAME, the text after Theorem 10.2: M(P_H) is homeomorphic to {Q=1}^H for each good Q, and for m >= 2 homotopy equivalent to the fixed set of the complex. It is stated for the polytopes P and P_H that it constructs.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace CONN.Small
open F1 F16 Module
open PT4.G (Cls Cls0 cl cl0)
open PU6 (IsPolytope)
open PT4.Grp (combAut)
open N3REC (GInv GEquiv)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

/-- the shape space of `P_K` and the fixed points of `K` in a space that is equivariantly homeomorphic to `M(P)` -/
theorem fixed_homeo {d : ℕ} {I : Type} {q : I → Fin d → ℝ} (s : MILROT.GG cs D ≃* combAut q) {N : ℕ} {δ : Sb q → ℕ} {K : Sb q} (y : Nod N δ K)
    {Y : Type} [TopologicalSpace Y] [MulAction (MILROT.GG cs D) Y] (Θ : Cls q ≃ₜ Y) (hΘ : ∀ (g : MILROT.GG cs D) c, Θ (s g • c) = g • Θ c) :
    ∃ E : Cls y.v ≃ₜ {z : Y // ∀ g : MILROT.GG cs D, s g ∈ K.1 → g • z = z}, ∀ c, (E c).1 = Θ (y.res c) := by
  have h1 : ∀ c, c ∈ Set.range y.res ↔ ∀ g : MILROT.GG cs D, s g ∈ K.1 → g • Θ c = Θ c := fun c => by
    rw [y.rng]
    constructor
    · intro h g hg; rw [← hΘ, h _ hg]
    · intro h g hg
      have h2 := h (s.symm g) (by rwa [MulEquiv.apply_symm_apply])
      rw [← hΘ, MulEquiv.apply_symm_apply] at h2
      exact Θ.injective h2
  let E2 : Set.range y.res ≃ₜ {z : Y // ∀ g : MILROT.GG cs D, s g ∈ K.1 → g • z = z} := Θ.subtype h1
  exact ⟨y.ce.isEmbedding.toHomeomorph.trans E2, fun c => rfl⟩

/-- **The text after Theorem 10.2.** Hand proof and fidelity: the head of the file. -/
theorem fixed_shapes (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {d : ℕ} (hd : 4 ≤ d) (hdim : DimOK cs d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : MILROT.GG cs (m * χ.order + 2) ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧
      (∀ (F : MvPolynomial B ℂ) (hF : MILROT.IsGood cs (m * χ.order + 2) F), ∃ Θ : Cls v ≃ₜ hF.Lev, ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls v), Θ (s g • c) = g • Θ c) ∧
      ∃ x : ∀ K : Q (fun _ : Sb v => True), Nod N (fun K => len K.1) K.1, (∀ K, Nonempty (Fcs N (fun K => len K.1) K (fun H _ => x H) (x K))) ∧ ∀ K,
        (∀ (F : MvPolynomial B ℂ) (hF : MILROT.IsGood cs (m * χ.order + 2) F) (Θ : Cls v ≃ₜ hF.Lev), (∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls v), Θ (s g • c) = g • Θ c) →
          ∃ E : Cls (x K).v ≃ₜ {z : hF.Lev // ∀ g : MILROT.GG cs (m * χ.order + 2), s g ∈ K.1.1 → g • z = z}, ∀ c, (E c).1 = Θ ((x K).res c)) ∧
        (2 ≤ m → ∀ b : Bool, ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (hr : MILROT.IsRot χ m b a),
          letI := a; haveI : GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨hr.inv⟩
          Nonempty (ContinuousMap.HomotopyEquiv (Cls (x K).v) {y : HXP3T95HT.R (MILROT.Kx χ m) // ∀ g : MILROT.GG cs (m * χ.order + 2), s g ∈ K.1.1 → g • y = y})) := by
  haveI : Nonempty B := hM.1
  obtain ⟨V, fV, v, s, h1, h2, h3⟩ := CONN.all_levels B W M cs hM χ m hm hd hdim N
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨r, hr, -⟩ := embed cs (m * χ.order + 2) hdim
  obtain ⟨⟨x, hx⟩, -⟩ := marked_small (q := v) hd h2 ⟨r.comp s.symm.toMonoidHom, hr.comp s.symm.injective⟩ N
  have h4 : ∀ (F : MvPolynomial B ℂ) (hF : MILROT.IsGood cs (m * χ.order + 2) F), ∃ Θ : Cls v ≃ₜ hF.Lev, ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls v), Θ (s g • c) = g • Θ c := fun F hF => by
    obtain ⟨Θ, -, h, -⟩ := h3 F hF
    exact ⟨Θ, h⟩
  refine ⟨V, fV, v, s, h1, h2, h4, x, hx, fun K => ⟨fun F hF Θ hΘ => fixed_homeo s (x K) Θ hΘ, fun hm2 b => ?_⟩⟩
  obtain ⟨⟨F, hF⟩, hall⟩ := PLZ1M.main_thm B W M cs hM χ m hm2
  obtain ⟨a, hr, he⟩ := hall F hF b
  refine ⟨a, hr, ?_⟩
  letI := a; haveI : GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨hr.inv⟩
  obtain ⟨Θ, hΘ⟩ := h4 F hF
  obtain ⟨E, -⟩ := fixed_homeo s (x K) Θ hΘ
  have he' : GEquiv (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) hF.Lev := he
  obtain ⟨u⟩ := he'.symm.fxe (K.1.1.comap s.toMonoidHom)
  exact ⟨E.toHomotopyEquiv.trans u⟩
end CONN.Small
end
#print axioms CONN.Small.fixed_shapes
