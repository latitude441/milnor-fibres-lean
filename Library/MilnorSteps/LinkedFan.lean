/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeClosed

@[expose] public section

/-! # The linked pairs of facets are the cones of the doubled cluster fan

The paper takes from its source on the doubled `m`-cluster fan a relation between facets, called "linked" (its fact F1). In the Lean files the relation is an explicit condition, `Linked`. This module proves that the two agree: `linked_fan`. No theorem is cited.

READER VERDICTS

* `PLZ5.linked_fan`: STRONGER than the cited fact (F1) of Appendix A: Linked pairs give exactly the maximal cones of a complete simplicial fan, (A,A) is linked, and the three printed symmetries hold. More: the cone determines the pair. That the cited paper's fan is this fan (these cones with their faces) is a reading of the definition, not a Lean statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

namespace PLZ5

open F1 F16 FUSSPL VIII11M FLATCHARTS

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

attribute [local instance] clo FUSSRED.Cop.linearOrder
attribute [local instance high] cdec

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

omit [DecidableEq B] [Finite W] in
/-- The cone of two finite sets of vertices is the cone of the pair in the doubled list of rays. -/
theorem tau_pr (A A' : Finset Cl) : (tau χ m (A : Set Cl) A' : Set (V × V)) = F75.coneOf (rj (rv χ m false) (rv χ m true)) (pr A A') := by
  rw [VIII11J.coneOf_cone]
  unfold tau VIII11J.cone
  congr 2
  ext x; constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨⟨false, v⟩, Finset.mem_coe.2 (mem_pr.2 (Or.inl ⟨rfl, hv⟩)), rfl⟩
    · exact ⟨⟨true, v⟩, Finset.mem_coe.2 (mem_pr.2 (Or.inr ⟨rfl, hv⟩)), rfl⟩
  · rintro ⟨⟨b, v⟩, hj, rfl⟩
    rcases mem_pr.1 (Finset.mem_coe.1 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : b = false := h1
      exact Or.inl ⟨v, h2, rfl⟩
    · obtain rfl : b = true := h1
      exact Or.inr ⟨v, h2, rfl⟩

include hM hst hm2 in
/-- A facet is a finite set with `n` elements. -/
theorem fcs_fin {A : Set Cl} (hA : A ∈ Fcs χ st m) : ∃ A₀ : Finset Cl, (A₀ : Set Cl) = A ∧ A₀.card = Fintype.card B := by
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ (one_le_two.trans hm2) hst hA
  have hf := A_fin hM χ hst h
  exact ⟨hf.toFinset, hf.coe_toFinset, A_card hM χ (one_le_two.trans hm2) hst (by rw [hf.coe_toFinset]; exact h)⟩

include hM hst hm2 in
/-- A facet is linked with itself. -/
theorem fcs_self {A : Set Cl} (hA : A ∈ Fcs χ st m) : Linked χ st m A A := by
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ (one_le_two.trans hm2) hst hA
  exact lk_self hM χ (one_le_two.trans hm2) hst h

include hM hst hm2 in
/-- The faces of the cones of the linked pairs are the cones of the list `Psi` of vertex sets. -/
theorem fanm_pts : Fanm χ st m = VIII11J.pts (rj (rv χ m false) (rv χ m true)) (Psi χ st m) := by
  have hF := fan_Psi hM χ hm2 hst
  ext σ; constructor
  · rintro ⟨T, ⟨A, hA, A', hA', hl, rfl⟩, h⟩
    obtain ⟨A, rfl, -⟩ := fcs_fin hM χ hm2 hst hA
    obtain ⟨A', rfl, -⟩ := fcs_fin hM χ hm2 hst hA'
    have hp : pr A A' ∈ Psi χ st m := (mem_Psi hM χ hm2 hst).2 ⟨A, A', ⟨hA, hA', hl⟩, subset_rfl⟩
    rw [tau_pr] at h
    obtain ⟨c, h1, rfl⟩ := (VIII11J.face_iff hF hp σ).1 h
    exact ⟨c, (mem_Psi hM χ hm2 hst).2 ⟨A, A', ⟨hA, hA', hl⟩, h1⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    have hp : pr A A' ∈ Psi χ st m := (mem_Psi hM χ hm2 hst).2 ⟨A, A', h, subset_rfl⟩
    exact ⟨_, ⟨A, h.1, A', h.2.1, h.2.2, rfl⟩, by rw [tau_pr]; exact (VIII11J.face_iff hF hp _).2 ⟨c, h1, rfl⟩⟩

include hM hst hm2 in
/-- If the cone of two facets is the cone of a linked pair, then the two pairs are equal. -/
theorem tau_det {A A' E E' : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (hA' : (A' : Set Cl) ∈ Fcs χ st m) (h : LK χ st m E E')
    (e : (tau χ m (A : Set Cl) A' : Set (V × V)) = tau χ m (E : Set Cl) E') : A = E ∧ A' = E' := by
  have hF := fan_Psi hM χ hm2 hst
  have hE : pr E E' ∈ Psi χ st m := (mem_Psi hM χ hm2 hst).2 ⟨E, E', h, subset_rfl⟩
  have key : ∀ S S' : Finset Cl, pr S S' ∈ Psi χ st m → pr S S' ⊆ pr A A' → pr S S' ⊆ pr E E' := fun S S' h1 h2 => by
    refine (VIII11J.sub_iff hF h1 hE).1 ?_
    rw [← tau_pr χ E E', ← e, tau_pr]
    exact VIII11J.cone_mono' h2
  have s1 : A ⊆ E := fun v hv => by
    have := key A ∅ ((mem_Psi hM χ hm2 hst).2 ⟨A, A, ⟨hA, hA, fcs_self hM χ hm2 hst hA⟩, fun j hj => by
      rcases mem_pr.1 hj with h | h
      · exact mem_pr.2 (Or.inl h)
      · exact absurd h.2 (Finset.notMem_empty _)⟩) (fun j hj => by
      rcases mem_pr.1 hj with h | h
      · exact mem_pr.2 (Or.inl h)
      · exact absurd h.2 (Finset.notMem_empty _))
    exact mem_pr1.1 (this (mem_pr1.2 hv))
  have s2 : A' ⊆ E' := fun v hv => by
    have := key ∅ A' ((mem_Psi hM χ hm2 hst).2 ⟨A', A', ⟨hA', hA', fcs_self hM χ hm2 hst hA'⟩, fun j hj => by
      rcases mem_pr.1 hj with h | h
      · exact absurd h.2 (Finset.notMem_empty _)
      · exact mem_pr.2 (Or.inr h)⟩) (fun j hj => by
      rcases mem_pr.1 hj with h | h
      · exact absurd h.2 (Finset.notMem_empty _)
      · exact mem_pr.2 (Or.inr h))
    exact mem_pr2.1 (this (mem_pr2.2 hv))
  have c := LK_card hM χ hm2 hst h
  have cA := LK_card hM χ hm2 hst (A := A) (A' := A) ⟨hA, hA, fcs_self hM χ hm2 hst hA⟩
  have cA' := LK_card hM χ hm2 hst (A := A') (A' := A') ⟨hA', hA', fcs_self hM χ hm2 hst hA'⟩
  exact ⟨Finset.eq_of_subset_of_card_le s1 (by rw [c.1, cA.1]), Finset.eq_of_subset_of_card_le s2 (by rw [c.2, cA'.1])⟩

omit [DecidableEq B] [Finite W] in
theorem fcs_vtx {A : Set Cl} (hA : A ∈ Fcs χ st m) : A ⊆ Vtx χ st m := by
  classical
  obtain ⟨C, g, hC, rfl⟩ := hA
  rintro v ⟨a, ha, rfl⟩
  refine ⟨a, g, hC.1.pl a ?_, rfl⟩
  unfold Wn at ha
  exact (Finset.mem_filter.1 ha).2

theorem fcs_wa (w : W) {A : Set Cl} (hA : A ∈ Fcs χ st m) : Wa cs w '' A ∈ Fcs χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  refine ⟨C, w * g, hC, ?_⟩
  have e : ∀ a, Wa cs w (cl χ st m a (F16.CoxeterSystem.geometricRepresentation cs g (lv χ a))) = cl χ st m a (F16.CoxeterSystem.geometricRepresentation cs (w * g) (lv χ a)) := fun a => by
    rw [Wa_cl]; congr 1; rw [map_mul]; rfl
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, e a⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, e a⟩

end Defs

attribute [local instance] clo FUSSRED.Cop.linearOrder

/-- **Fact F1.** PRINTED TEXT. "There is a relation between facets, called linked, such that the cones `τ(A,B)` spanned by `ρ_1(A)` and `ρ_2(B)`, for the linked pairs `(A,B)`, are the maximal cones of the fan `𝓜`. The pairs `(A,A)` are linked." Then the fact says that the group `W`, the multiplication by `ζ` and the
complex conjugation map the cones to cones: `w τ(A,B) = τ(wA,wB)`, `ζ τ(A,B) = τ(RB,A)`, and the conjugate of `τ(A,B)` is `τ(S_1 A, S_2 B)`.

HAND PROOF. (1) Let `Psi` be the list of the pairs `c = (A_1, B_1)` of sets of vertices that are contained in a linked pair of facets, and let the ray of a vertex of the first (second) copy be `ρ_1` (`ρ_2`). The library proves, for each finite irreducible `W`, that the cones of `Psi` are a complete simplicial fan
(`fan_Psi`), and that the maximal members of `Psi` are the linked pairs of facets (`fac_Psi`).
(2) `Fanm` is the set of all faces of the cones `τ(A,A')` over the linked pairs. A face of a simplicial cone is the cone of a subset of its rays. So `Fanm` is the set of the cones of `Psi` (`fanm_pts`), and it is a complete simplicial fan. In such a fan the maximal cones are the cones of the maximal members of the list. This gives
the first two clauses.
(3) The pair is determined by the cone (`tau_det`). Let `τ(A,A') = τ(E,E')`, `(E,E')` linked, all four facets. Each ray of `τ(A,A')` is a ray of the fan on `τ(E,E')`, so it is a ray of this simplicial cone, and the rays of the two copies are different. So `A ⊆ E` and `A' ⊆ E'`. All facets have `n` vertices, so `A = E`, `A' = E'`.
(4) So if `τ(A,A')` is a maximal cone, it is `τ(E,E')` for a linked pair, and `(A,A') = (E,E')` is linked. The converse is (2).
(5) The pairs `(A,A)` are linked, and the images of a linked pair under `W`, `(A,A') ↦ (RA',A)` and `(A,A') ↦ (S_1 A, S_2 A')` are linked (library). The maps `w`, `ζ` and the conjugation are linear over the real numbers and map the rays to the rays of the images of the vertices. So they map cones to cones as stated.

FIDELITY. `Linked A A'` is the explicit condition of the library on the lifts of the labels of the two facets. `tau A A'` is `τ(A,A')`, the cone spanned by `ρ_1(A)` and `ρ_2(A')`. `Fanm` is the fan of the source of the paper: that paper defines the doubled fan as these cones with all their faces. `VIII11J.IsCSFan` says: a finite set of simplicial cones with all
faces, two cones meet in a common face, the union is the space; `maxC` is the set of the maximal cones. Clause 2 is the first printed sentence. Clause 3 says more: for two facets, "linked" is the same as "the cone is a maximal cone of the fan", so this property fixes the relation and there is no other choice. Clause 4 is `(A,A)`. Clause 5 is
the three symmetries (`Wa w`, `Rm`, `S1`, `S2` are the maps of the vertices; `ze` is `ζ`, `cjL` the conjugation). `W` is any finite irreducible Coxeter group, `m ≥ 2`, either two-colouring. DIFFERENCE. The paper cites this fact. Here it is proved for the fan as defined above; that the source of the paper uses the same definition is read, not proved in Lean. -/
theorem linked_fan {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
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
  have hF := fan_Psi hM χ hm2 hst
  have hmax : ∀ T, T ∈ VIII11J.maxC (Fanm χ st m) ↔ ∃ A ∈ Fcs χ st m, ∃ A' ∈ Fcs χ st m, Linked χ st m A A' ∧ T = (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) := fun T => by
    rw [fanm_pts hM χ hm2 hst, VIII11J.max_iff hF]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨A, A', h, rfl⟩ := (fac_Psi hM χ hm2 hst).1 hc
      exact ⟨A, h.1, A', h.2.1, h.2.2, (tau_pr χ A A').symm⟩
    · rintro ⟨A, hA, A', hA', hl, rfl⟩
      obtain ⟨A, rfl, -⟩ := fcs_fin hM χ hm2 hst hA
      obtain ⟨A', rfl, -⟩ := fcs_fin hM χ hm2 hst hA'
      exact ⟨_, (fac_Psi hM χ hm2 hst).2 ⟨A, A', ⟨hA, hA', hl⟩, rfl⟩, tau_pr χ A A'⟩
  have hdet : ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, ∀ E ∈ Fcs χ st m, ∀ E' ∈ Fcs χ st m, Linked χ st m E E' →
      (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = tau χ m E E' → A = E ∧ A' = E' := fun A hA A' hA' E hE E' hE' hl e => by
    obtain ⟨A, rfl, -⟩ := fcs_fin hM χ hm2 hst hA
    obtain ⟨A', rfl, -⟩ := fcs_fin hM χ hm2 hst hA'
    obtain ⟨E, rfl, -⟩ := fcs_fin hM χ hm2 hst hE
    obtain ⟨E', rfl, -⟩ := fcs_fin hM χ hm2 hst hE'
    obtain ⟨h1, h2⟩ := tau_det hM χ hm2 hst hA hA' ⟨hE, hE', hl⟩ e
    exact ⟨by rw [h1], by rw [h2]⟩
  refine ⟨?_, hmax, fun A hA A' hA' => ⟨⟨fun h => (hmax _).2 ⟨A, hA, A', hA', h, rfl⟩, fun h => ?_⟩, hdet A hA A' hA'⟩, fun A hA => fcs_self hM χ hm2 hst hA, fun A hA A' hA' hl => ?_⟩
  · rw [fanm_pts hM χ hm2 hst]; exact VIII11J.csfan hF
  · obtain ⟨E, hE, E', hE', hl, e⟩ := (hmax _).1 h
    obtain ⟨rfl, rfl⟩ := hdet A hA A' hA' E hE E' hE' hl e
    exact hl
  · obtain ⟨-, hu⟩ := VIII11M.unitProof_VIII11M cs hM χ m hm2
    obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, aS1, aS2, -, -, -, hlk, -, -, -, hz⟩, -, -⟩ := hu st hst
    refine ⟨fun w => ⟨fcs_wa χ w hA, fcs_wa χ w hA', ?_, W_tau χ w hA hA'⟩, hz A hA A' hA' hl, (aS1.2 A (fcs_vtx χ hA)).1 hA, (aS2.2 A' (fcs_vtx χ hA')).1 hA', ?_, cj_tau hM χ hst hA hA'⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      exact (hlk v v' (hl v hv v' hv')).1 w
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      exact (hlk v v' (hl v hv v' hv')).2.2

end PLZ5
