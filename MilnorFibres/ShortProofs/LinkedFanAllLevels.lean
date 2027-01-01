/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.LinkedFan
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.RhoSimple
public import Library.MilnorSteps.LinkedFan
public import MilnorFibres.ShortProofs.AppendixAllLevels
public import MilnorFibres.ShortProofs.RetractAllLevels

@[expose] public section

/-!
# Fact (F1) of Appendix A for every level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Appendix A, fact (F1): the cones `τ(A,B)` spanned by `ρ_1(A)` and `ρ_2(B)`, for the linked pairs `(A,B)` of facets, are the maximal cones of the doubled fan, the pairs `(A,A)` are linked, and
`w τ(A,B) = τ(wA,wB)`, `ζ τ(A,B) = τ(RB,A)`, and the conjugate of `τ(A,B)` is `τ(S_1 A, S_2 B)`.

HAND PROOF. The proof is that of `PLZ5.linked_fan` (`m ≥ 2`), with three inputs for `m ≥ 1`.
1. The pairs of vertex sets that lie in a linked pair of facets are the cones of a complete simplicial fan, and its maximal members are the linked pairs (`K1.FLATCHARTS.fan_Psi`, `K1.FLATCHARTS.fac_Psi`, every `m ≥ 1`).
2. A face of a simplicial cone is the cone of a subset of its rays, so the set of all faces of the cones `τ(A,A')` over linked pairs is this fan, and its maximal cones are the `τ(A,A')`. If `τ(A,A') = τ(E,E')` with `(E,E')` linked, then each ray of the first is a ray of the second, and the rays of the two copies differ; so `A ⊆ E`
and `A' ⊆ E'`, and all facets have `n` vertices, so there is equality. So a pair of facets is linked exactly if its cone is a maximal cone, and the cone determines the pair.
3. The pairs `(A,A)` are linked, and `(A,A') ↦ (wA,wA')`, `(A,A') ↦ (RA',A)`, `(A,A') ↦ (S_1 A,S_2 A')` keep linked pairs (`VIII11M.p1119`; its proof uses only `m ≥ 1`). The maps `w`, `ζ` and the conjugation are linear over the real numbers and carry the rays to the rays of the image vertices, so they carry cones to cones as stated.
The command `port_level` makes the forms for `m ≥ 1` of the small lemmas; the kernel checks each.

FIDELITY. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m ≥ 1`. `Fcs` is the set of the facets of the complex, `Linked` the explicit condition on the lifts of the labels, `tau χ m A A'` the cone `τ(A,A')`, `Fanm` the set of these cones for linked pairs with all their faces, `VIII11J.IsCSFan` says that it is a finite complete simplicial
fan, and `VIII11J.maxC` is the set of its maximal cones. `Wa w`, `Rm`, `S1`, `S2` act on the vertices; `ze` is the multiplication by `ζ`, `cjL` the conjugation. The conclusion is word for word that of `PLZ5.linked_fan`, with `1 ≤ m` in the place of `2 ≤ m`.
What it does not say: facts (F2) and (F3), which are in `FanFactsAllLevels`, and the remark of (F1) that "linked" does not depend on the lift.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
port_level PLZ5.fcs_fin PLZ5.fcs_self PLZ5.fanm_pts PLZ5.tau_det VIII11M.p1119

set_option maxHeartbeats 2000000
noncomputable section
namespace MilnorFibres.LinkedFanAllLevels
open F1 F16 FUSSPL VIII11M FLATCHARTS PLZ5
set_option quotPrecheck false
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo FUSSRED.Cop.linearOrder
attribute [local instance high] cdec

/-- **Fact (F1), every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem linked_fan_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    VIII11J.IsCSFan (Fanm χ st m) ∧
    (∀ T, T ∈ VIII11J.maxC (Fanm χ st m) ↔ ∃ A ∈ Fcs χ st m, ∃ A' ∈ Fcs χ st m, Linked χ st m A A' ∧ T = (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ)))) ∧
    (∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, (Linked χ st m A A' ↔ (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) ∈ VIII11J.maxC (Fanm χ st m)) ∧
      ∀ E ∈ Fcs χ st m, ∀ E' ∈ Fcs χ st m, Linked χ st m E E' → (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = tau χ m E E' → A = E ∧ A' = E') ∧
    (∀ A ∈ Fcs χ st m, Linked χ st m A A) ∧
    ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, Linked χ st m A A' →
      (∀ w : W, Wa cs w '' A ∈ Fcs χ st m ∧ Wa cs w '' A' ∈ Fcs χ st m ∧ Linked χ st m (Wa cs w '' A) (Wa cs w '' A') ∧
        FUSSRAY.wL cs w '' (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = tau χ m (Wa cs w '' A) (Wa cs w '' A')) ∧
      (Rm χ st '' A' ∈ Fcs χ st m ∧ Linked χ st m (Rm χ st '' A') A ∧ ze χ m '' (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = tau χ m (Rm χ st '' A') A) ∧
      S1 '' A ∈ Fcs χ st m ∧ S2 χ st '' A' ∈ Fcs χ st m ∧ Linked χ st m (S1 '' A) (S2 χ st '' A') ∧
        cjL B '' (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = tau χ m (S1 '' A) (S2 χ st '' A') := by
  have hF := K1.FLATCHARTS.fan_Psi hM χ hm2 hst
  have hmax : ∀ T, T ∈ VIII11J.maxC (Fanm χ st m) ↔ ∃ A ∈ Fcs χ st m, ∃ A' ∈ Fcs χ st m, Linked χ st m A A' ∧ T = (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) := fun T => by
    rw [LV1.PLZ5.fanm_pts hM χ hm2 hst, VIII11J.max_iff hF]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨A, A', h, rfl⟩ := (K1.FLATCHARTS.fac_Psi hM χ hm2 hst).1 hc
      exact ⟨A, h.1, A', h.2.1, h.2.2, (tau_pr χ A A').symm⟩
    · rintro ⟨A, hA, A', hA', hl, rfl⟩
      obtain ⟨A, rfl, -⟩ := LV1.PLZ5.fcs_fin hM χ hm2 hst hA
      obtain ⟨A', rfl, -⟩ := LV1.PLZ5.fcs_fin hM χ hm2 hst hA'
      exact ⟨_, (K1.FLATCHARTS.fac_Psi hM χ hm2 hst).2 ⟨A, A', ⟨hA, hA', hl⟩, rfl⟩, tau_pr χ A A'⟩
  have hdet : ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, ∀ E ∈ Fcs χ st m, ∀ E' ∈ Fcs χ st m, Linked χ st m E E' →
      (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = tau χ m E E' → A = E ∧ A' = E' := fun A hA A' hA' E hE E' hE' hl e => by
    obtain ⟨A, rfl, -⟩ := LV1.PLZ5.fcs_fin hM χ hm2 hst hA
    obtain ⟨A', rfl, -⟩ := LV1.PLZ5.fcs_fin hM χ hm2 hst hA'
    obtain ⟨E, rfl, -⟩ := LV1.PLZ5.fcs_fin hM χ hm2 hst hE
    obtain ⟨E', rfl, -⟩ := LV1.PLZ5.fcs_fin hM χ hm2 hst hE'
    obtain ⟨h1, h2⟩ := LV1.PLZ5.tau_det hM χ hm2 hst hA hA' ⟨hE, hE', hl⟩ e
    exact ⟨by rw [h1], by rw [h2]⟩
  refine ⟨?_, hmax, fun A hA A' hA' => ⟨⟨fun h => (hmax _).2 ⟨A, hA, A', hA', h, rfl⟩, fun h => ?_⟩, hdet A hA A' hA'⟩, fun A hA => LV1.PLZ5.fcs_self hM χ hm2 hst hA, fun A hA A' hA' hl => ?_⟩
  · rw [LV1.PLZ5.fanm_pts hM χ hm2 hst]; exact VIII11J.csfan hF
  · obtain ⟨E, hE, E', hE', hl, e⟩ := (hmax _).1 h
    obtain ⟨rfl, rfl⟩ := hdet A hA A' hA' E hE E' hE' hl e
    exact hl
  · obtain ⟨-, -, aS1, aS2, -, -, -, hlk, -, -, -, hz⟩ := LV1.VIII11M.p1119 χ hM hm2 hst
    refine ⟨fun w => ⟨fcs_wa χ w hA, fcs_wa χ w hA', ?_, W_tau χ w hA hA'⟩, hz A hA A' hA' hl, (aS1.2 A (PLZ5.fcs_vtx χ hA)).1 hA, (aS2.2 A' (PLZ5.fcs_vtx χ hA')).1 hA', ?_, cj_tau hM χ hst hA hA'⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      exact (hlk v v' (hl v hv v' hv')).1 w
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      exact (hlk v v' (hl v hv v' hv')).2.2
end MilnorFibres.LinkedFanAllLevels
end
