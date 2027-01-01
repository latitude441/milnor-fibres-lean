/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OffOfHalf
public import Library.MilnorTools.PermOfHeart

@[expose] public section

/-!
# The space of the stability conditions covers the regular quotient

HAND PROOF.
1. `place`. Let a functor `Θ` of the twist group permute the members of a reachable collection `Y` by `q`. By hypothesis there is `w ∈ W` such that `Θ` acts on the labels of the family as `w`. The labels of `Y` are the vertices of a facet of the complex. So the label of `Y_(q i)` is `w` times the label of `Y_i`. Two vertices of one facet that differ by an element of `W` have places that differ by a shift. In one facet such vertices are equal (`vtx_lift`). The labels of one collection are different, so `q i = i`.
2. `unitProof_END1`. Connected and simply connected are clauses of `unitProof_TOPN`. The homeomorphism `Ω` from the quotient by the twist group onto the regular quotient, with its description by the flat coordinates, is `unitProof_HOMEON`. By `unitProof_WACT` each functor of the twist group acts on the labels as an element of `W`. So step 1 gives the hypothesis of `unitProof_FREEN`, and the twist group acts freely, with the quotient map as its quotient covering. The composition with `Ω` is a covering of the regular quotient.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace HOMEON

open CategoryTheory SMCD DN FLATCHARTS

open F1 F16 FUSSPL VIII11M

open Filter Topology in
attribute [local instance] vtop in
def UNIT_END1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (B W : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
    (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → VIII10C.IsOrient M → ∀ (χ : Bicolouring cs) (st : B → B),
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) → ∀ S : B → DQN B ((m : ℤ) + 2), HEARTN.Simples ((m : ℤ) + 2) B S →
    ConnectedSpace (StabN B ((m : ℤ) + 2)) ∧ SimplyConnectedSpace (StabN B ((m : ℤ) + 2)) ∧
    (∀ (g : FREEN.BrN B ((m : ℤ) + 2)) (σ : StabN B ((m : ℤ) + 2)), g • σ = σ → g = 1) ∧
    (∀ σ : StabN B ((m : ℤ) + 2), ∃ V ∈ 𝓝 σ, ∀ g : FREEN.BrN B ((m : ℤ) + 2), ((fun τ => g • τ) '' V ∩ V).Nonempty → g = 1) ∧
    IsQuotientCoveringMap (Quotient.mk'' : StabN B ((m : ℤ) + 2) → StabBrN B ((m : ℤ) + 2)) (FREEN.BrN B ((m : ℤ) + 2)) ∧
    ∃ a, CONFN.Family χ st m S a ∧ ∃ Ω : StabBrN B ((m : ℤ) + 2) ≃ₜ MoW cs,
      (∀ (σ : StabN B ((m : ℤ) + 2)) (Y : B → DQN B ((m : ℤ) + 2)), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) →
        (∃ z : Mo cs, IsPt χ st m (a Y) σ Y z.1) ∧ ∀ z : Mo cs, IsPt χ st m (a Y) σ Y z.1 → Ω (Quotient.mk'' σ) = cmo cs z ∧
          ∀ e, IsFlat χ st m z.1 (CONFN.vs (a Y)) e → ∀ᶠ τ in 𝓝 σ, ∃ z' : Mo cs, z'.1 ∈ e.source ∧ Ω (Quotient.mk'' τ) = cmo cs z' ∧ ∀ i, Complex.I * e z'.1 ⟨a Y i, mem_vs (a Y) i⟩ = τ.Z (Y i)) ∧
      IsQuotientCoveringMap (fun σ : StabN B ((m : ℤ) + 2) => Ω (Quotient.mk'' σ)) (FREEN.BrN B ((m : ℤ) + 2)) ∧ IsCoveringMap (fun σ : StabN B ((m : ℤ) + 2) => Ω (Quotient.mk'' σ))

end HOMEON

namespace HOMEON

open CategoryTheory SMCD DN FLATCHARTS

open F1 F16 FUSSPL VIII11M

attribute [local instance] clo vtop

/-- the input of 6.2: a functor of the twist group that permutes the members of a reachable collection keeps each label -/
theorem place {m : ℕ} (hm2 : 2 ≤ m) {B W : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M)
    {χ : Bicolouring cs} {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) {S : B → DQN B ((m : ℤ) + 2)}
    {a : (B → DQN B ((m : ℤ) + 2)) → B → Set ((ℤ × B) × (B →₀ ℝ))} (ha : CONFN.Family χ st m S a)
    (h : ∀ Θ, KTWIST.TwGen (fun X => ∃ b : B, IsSimpleAtN ((m : ℤ) + 2) b X) Θ → ∃ w, CONFN.Acts cs S a Θ w) : FREEN.PLACE ((m : ℤ) + 2) B S := by
  intro Θ hΘ Y hY q hq
  obtain ⟨w, hw⟩ := h Θ hΘ
  obtain ⟨h1, h2⟩ := hw Y hY
  have h3 := ha.names Y _ q hY h1 hq
  have hm : 1 ≤ m := by omega
  obtain ⟨g1, g2, -⟩ := ha.fac Y hY
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst g2
  refine Equiv.ext fun i => g1 ?_
  show a Y (q i) = a Y i
  have mem : ∀ i, a Y i ∈ (CONFN.vs (a Y) : Set (Set ((ℤ × B) × (B →₀ ℝ)))) := fun i => Finset.mem_coe.2 (mem_vs _ i)
  obtain ⟨x, hx, e1⟩ := (hF.vec _).1 (mem i)
  obtain ⟨x', hx', e2⟩ := (hF.vec _).1 (mem (q i))
  have h4 : cl χ st m x' (y x') = cl χ st m x (F16.CoxeterSystem.geometricRepresentation cs w (y x)) := by rw [← e2, ← h3 i, h2 i, e1, Wa_cl]
  obtain ⟨k, hk⟩ := CONFN.cl_sl hM χ hst h4
  rw [e1, e2, hk]
  exact (FIVEFLIPS.vtx_lift hM χ hst hF hx' k).symm

theorem unitProof_END1 : UNIT_END1 := by
  intro m hm2 B W _ _ _ _ _ _ M cs hM hB hQ χ st hst S hS
  have h3 : (3 : ℤ) ≤ (m : ℤ) + 2 := by omega
  have hD : REDUC.DynR B := ⟨M, W, inferInstance, inferInstance, cs, hB, hQ⟩
  obtain ⟨-, -, c1, c2⟩ := TOPN.unitProof_TOPN ((m : ℤ) + 2) h3 B hD
  obtain ⟨⟨a, ha⟩, h⟩ := unitProof_HOMEON m hm2 B W M cs hM hB hQ χ st hst S hS
  obtain ⟨-, -, Ω, hΩ, -⟩ := h a ha
  have h4 := (CONFN.unitProof_WACT m hm2 B W M cs hM hB hQ χ st hst S hS a ha).1
  obtain ⟨f1, f2, f3⟩ := FREEN.unitProof_FREEN ((m : ℤ) + 2) h3 B hD S hS (place hm2 hM hst ha fun Θ hΘ => (h4 Θ hΘ).exists)
  have f4 : IsQuotientCoveringMap (fun σ : StabN B ((m : ℤ) + 2) => Ω (Quotient.mk'' σ)) (FREEN.BrN B ((m : ℤ) + 2)) := f3.homeomorph_comp Ω
  exact ⟨c1, c2, f1, f2, f3, a, ha, Ω, hΩ, f4, f4.isCoveringMap⟩

end HOMEON
