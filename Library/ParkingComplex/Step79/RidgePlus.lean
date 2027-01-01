/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Kit

@[expose] public section

/-!
# A wall in the first copy

HAND PROOF. Let a facet of the doubled complex be given by lists `e`, `e'` of clusters `C`, `C'`, a group element `u` and a sheet `r`. Let `c'` be
another facet that contains all its vertices with the exception of one vertex `a` in the first copy. The theorem `ridge_plus` says that `a` is the
vertex over `e_(i_0)`, and that `c'` belongs to the cluster `C` with `e_(i_0)` replaced by a new root `a_1`, to `C'`, and to a group element `u'` and
a sheet `r'` with `u' x = u x` for the other labels of `C` and `u' r' = u r`. Proof: `c'` contains the whole second half, so its second cluster is
`C'` and `u' r'` acts as `u r` on the vectors `x_b`, `b ∈ C'`, which are a basis. A count of elements gives exactly one new vertex, in the first copy.
Its root is not in `C`: if it were, the uniqueness of the sheet would give the first facet. The other points agree.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.RidgePlus

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem sheet_reenum (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r : W) (d d' e e' : B → B →₀ ℝ)
    (h1 : Finset.univ.image d = Finset.univ.image e) (h2 : Finset.univ.image d' = Finset.univ.image e')
    (x : XiVtx B) :
    (∃ s, F79.Kit.sheetVtx cs χ u r d d' s = x) ↔ (∃ s, F79.Kit.sheetVtx cs χ u r e e' s = x) := by
  have key : ∀ (d d' e e' : B → B →₀ ℝ), Finset.univ.image d ⊆ Finset.univ.image e →
      Finset.univ.image d' ⊆ Finset.univ.image e' →
      ∀ s, ∃ t, F79.Kit.sheetVtx cs χ u r e e' t = F79.Kit.sheetVtx cs χ u r d d' s := by
    intro d d' e e' hs hs' s
    rcases s with i | j
    · obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 (hs (Finset.mem_image_of_mem d (Finset.mem_univ i)))
      exact ⟨Sum.inl i', by rw [F79.Kit.sheetVtx_inl, F79.Kit.sheetVtx_inl, hi']⟩
    · obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 (hs' (Finset.mem_image_of_mem d' (Finset.mem_univ j)))
      exact ⟨Sum.inr j', by rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, hj']⟩
  constructor
  · rintro ⟨s, rfl⟩
    exact key d d' e e' (Finset.subset_of_eq h1) (Finset.subset_of_eq h2) s
  · rintro ⟨s, rfl⟩
    exact key e e' d d' (Finset.subset_of_eq h1.symm) (Finset.subset_of_eq h2.symm) s

theorem ridge_plus (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (e e' : B → B →₀ ℝ) (u r : W) (he : Function.Injective e) (he' : Function.Injective e')
    (hC : IsCluster χ (Finset.univ.image e)) (hC' : IsCluster χ (Finset.univ.image e'))
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    {c c' : Finset (XiVtx B)} (hce : ∀ x, x ∈ c ↔ ∃ s, F79.Kit.sheetVtx cs χ u r e e' s = x)
    (hc' : c' ∈ facets (Xi cs χ ω k)) (a : XiVtx B) (ha : a ∈ c) (hhalf : a.half = false) (hne : c' ≠ c)
    (hsub : c.erase a ⊆ c') :
    ∃ (i0 : B) (a1 : B →₀ ℝ) (u' r' : W), a = F79.Kit.sheetVtx cs χ u r e e' (Sum.inl i0) ∧ a1 ∉ Set.range e ∧
      IsCluster χ (Finset.univ.image (Function.update e i0 a1)) ∧
      SheetAdj cs χ ω k (Finset.univ.image (Function.update e i0 a1)) (Finset.univ.image e') r' ∧
      (∀ i, i ≠ i0 → CoxeterSystem.geometricRepresentation cs u' (xv χ (e i)) =
        CoxeterSystem.geometricRepresentation cs u (xv χ (e i))) ∧
      CoxeterSystem.geometricRepresentation cs (u' * r') = CoxeterSystem.geometricRepresentation cs (u * r) ∧
      ∀ x, x ∈ c' ↔ ∃ s, F79.Kit.sheetVtx cs χ u' r' (Function.update e i0 a1) e' s = x := by
  obtain ⟨s0, hs0⟩ := (hce a).1 ha
  obtain ⟨i0, rfl⟩ : ∃ i0, s0 = Sum.inl i0 := by
    rcases s0 with i0 | j0
    · exact ⟨i0, rfl⟩
    · exfalso
      have h : true = false := (congrArg XiVtx.half hs0).trans hhalf
      exact absurd h (by decide)
  obtain ⟨d, d', u', r', hd, hd', hD, hD', hr', hce'⟩ := F79.Kit.exists_sheet_enum cs χ ω k hc'
  have hinj := F79.Kit.sheetVtx_injective cs χ u r e e' he he'
  have hmem : ∀ s, s ≠ Sum.inl i0 → F79.Kit.sheetVtx cs χ u r e e' s ∈ c' := fun s hs =>
    hsub (Finset.mem_erase.2 ⟨fun h => hs (hinj (h.trans hs0.symm)), (hce _).2 ⟨s, rfl⟩⟩)
  obtain ⟨himg', hrep'⟩ := F79.Kit.minus_part cs χ u r u' r' e e' d d' he' hd' c' hce'
    (fun j => hmem (Sum.inr j) Sum.inr_ne_inl)
  obtain ⟨b', hb'⟩ := F79.Kit.exists_labelBasis cs hM χ e' hC'
  have hσ : CoxeterSystem.geometricRepresentation cs (u' * r') =
      CoxeterSystem.geometricRepresentation cs (u * r) :=
    F79.Kit.rep_eq_of_labels cs χ e' b' hb' (u' * r') (u * r) hrep'
  have hplus : ∀ i, i ≠ i0 → ∃ i', d i' = e i ∧
      CoxeterSystem.geometricRepresentation cs u' (xv χ (e i)) =
        CoxeterSystem.geometricRepresentation cs u (xv χ (e i)) := by
    intro i hi
    obtain ⟨s, hs⟩ := (hce' _).1 (hmem (Sum.inl i) (fun h => hi (Sum.inl_injective h)))
    rcases s with i' | j'
    · have h1 : d i' = e i := congrArg (fun v : XiVtx B => v.vtx.root) hs
      have h2 : CoxeterSystem.geometricRepresentation cs u' (xv χ (d i')) =
          CoxeterSystem.geometricRepresentation cs u (xv χ (e i)) :=
        congrArg (fun v : XiVtx B => v.vtx.pt) hs
      rw [h1] at h2
      exact ⟨i', h1, h2⟩
    · exfalso
      have h3 : true = false := congrArg XiVtx.half hs
      exact absurd h3 (by decide)
  have hplus2 : ∀ i, i ≠ i0 → CoxeterSystem.geometricRepresentation cs u' (xv χ (e i)) =
      CoxeterSystem.geometricRepresentation cs u (xv χ (e i)) := by
    intro i hi
    obtain ⟨-, -, h⟩ := hplus i hi
    exact h
  have hcimg : c = Finset.univ.image (F79.Kit.sheetVtx cs χ u r e e') := by
    ext x
    simp only [hce x, Finset.mem_image, Finset.mem_univ, true_and]
  have hccard : c.card = 2 * Fintype.card B := by
    rw [hcimg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum]
    omega
  have hc'card : c'.card = 2 * Fintype.card B := F79.Kit.card_facet cs χ ω k hc'
  obtain ⟨a', ha'c', ha'c, -, -⟩ := F79.Kit.ridge_new c c' (hc'card.trans hccard.symm) a ha hne hsub
  obtain ⟨s1, hs1⟩ := (hce' a').1 ha'c'
  obtain ⟨i1, rfl⟩ : ∃ i1, s1 = Sum.inl i1 := by
    rcases s1 with i1 | j1
    · exact ⟨i1, rfl⟩
    ·
      exfalso
      have hm : d' j1 ∈ Finset.univ.image e' := by
        rw [← himg']
        exact Finset.mem_image_of_mem d' (Finset.mem_univ j1)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
      apply ha'c
      refine (hce a').2 ⟨Sum.inr j, ?_⟩
      rw [← hs1, F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, hj, hσ]
  have hA : ∀ i, i ≠ i0 → d i1 ≠ e i := by
    intro i hi hdi
    apply ha'c
    refine (hce a').2 ⟨Sum.inl i, ?_⟩
    rw [← hs1, F79.Kit.sheetVtx_inl, F79.Kit.sheetVtx_inl, hdi, hplus2 i hi]
  have hB : d i1 ≠ e i0 := by
    intro hdi
    have hsub' : Finset.univ.image e ⊆ Finset.univ.image d := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hi : i = i0
      · rw [hi]
        exact Finset.mem_image.2 ⟨i1, Finset.mem_univ _, hdi⟩
      · obtain ⟨i', hi', -⟩ := hplus i hi
        exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi'⟩
    have himg : Finset.univ.image d = Finset.univ.image e :=
      (Finset.eq_of_subset_of_card_le hsub' ((Finset.card_image_of_injective Finset.univ hd).trans
        (Finset.card_image_of_injective Finset.univ he).symm).le).symm
    have hr'' : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r' := by
      rw [← himg, ← himg']
      exact hr'
    have hrr : r = r' := HXT60.sheet_unique cs χ ω hω k (F79.Base.clusterSpans cs hM χ)
      (Finset.univ.image e) (Finset.univ.image e') hC hC' r r' hr hr''
    rw [← hrr] at hσ
    have hu : CoxeterSystem.geometricRepresentation cs u' = CoxeterSystem.geometricRepresentation cs u := by
      calc CoxeterSystem.geometricRepresentation cs u'
          = CoxeterSystem.geometricRepresentation cs (u' * r * r⁻¹) := by rw [mul_inv_cancel_right]
        _ = CoxeterSystem.geometricRepresentation cs (u' * r) *
              CoxeterSystem.geometricRepresentation cs r⁻¹ := map_mul _ _ _
        _ = CoxeterSystem.geometricRepresentation cs (u * r) *
              CoxeterSystem.geometricRepresentation cs r⁻¹ := by rw [hσ]
        _ = CoxeterSystem.geometricRepresentation cs (u * r * r⁻¹) := (map_mul _ _ _).symm
        _ = CoxeterSystem.geometricRepresentation cs u := by rw [mul_inv_cancel_right]
    apply ha'c
    refine (hce a').2 ⟨Sum.inl i0, ?_⟩
    rw [← hs1, F79.Kit.sheetVtx_inl, F79.Kit.sheetVtx_inl, hdi, hu]
  have ha1 : d i1 ∉ Set.range e := by
    rintro ⟨i, hi⟩
    by_cases h : i = i0
    · rw [h] at hi
      exact hB hi.symm
    · exact hA i h hi.symm
  have hDimg : Finset.univ.image (Function.update e i0 (d i1)) = Finset.univ.image d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [F79.Kit.image_update e he i0 (d i1), Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨hx0, hx⟩
      · exact Finset.mem_image_of_mem d (Finset.mem_univ i1)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        have hi : i ≠ i0 := fun h => hx0 (by rw [h])
        obtain ⟨i', hi', -⟩ := hplus i hi
        exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi'⟩
    · exact ((Finset.card_image_of_injective Finset.univ hd).trans
        (Finset.card_image_of_injective Finset.univ (F79.Kit.injective_update e he i0 (d i1) ha1)).symm).le
  refine ⟨i0, d i1, u', r', hs0.symm, ha1, ?_, ?_, hplus2, hσ, ?_⟩
  · rw [hDimg]
    exact hD
  · rw [hDimg, ← himg']
    exact hr'
  · intro x
    rw [hce' x]
    exact sheet_reenum cs χ u' r' d d' (Function.update e i0 (d i1)) e' hDimg.symm himg' x

end U3

end F79.RidgePlus
