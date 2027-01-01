/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.ToRightInsInl
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.CJCoordOther
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step73.Supp
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step16.CpfApi
public import Mathlib
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.ProdOtherColourFundW
public import Library.MilnorTools.SparseWindow
public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Compression
public import Library.ThirdParty.AlgebraicTopology.Cellular.EulerCharacteristic.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Contractible
public import Library.ThirdParty.Extra.AlgebraicTopology.Sphere.BouquetCohomology

@[expose] public section

/-!
# Complexes of dimension at most one are wedges of spheres

HAND PROOF.
1. `card_cells`: the cells of dimension `n` of the realization of `K` are the faces with `n + 1` vertices.
2. `order`: let each nonempty proper part `A` of a finite set `F` have a member of `F` outside `A` that is adjacent to a member of `A`. Then `F` has a list in which each member after the first is adjacent to an earlier one. Build the list by adding one member at a time.
3. `no_sep`: if each face of `L` is inside `U` or disjoint from `U`, the realization is the disjoint union of two closed sets, so both are open and closed. If `L` has a vertex in `U` and one outside `U`, both sets are nonempty, and the realization is not connected.
4. `shell_low`: let `L` have dimension `k ≤ 1`, and be path-connected if `k = 1`. For `k = 0` each order of the vertices is a shelling. For `k = 1`, step 3 shows that each proper nonempty set of edges meets another edge, and that each vertex is on an edge. The list of step 2 is a shelling: an edge meets the earlier edges in a nonempty set of vertices.
5. `wedge_low`: a shellable complex of dimension `k` is homotopy equivalent to a wedge of `k`-spheres (`wedge_from_shelling`).

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace SkelH

open Finset F1 Topology CategoryTheory CategoryTheory.Limits TauCeti

open Topology.RelCWComplex

open scoped ContinuousMap unitInterval

variable {V : Type} [DecidableEq V]

section Hom

open AbstractSimplicialComplex

/-- The number of cells is the number of faces. -/
theorem card_cells {K : Finset (Finset V)} (hK : IsComplex K) (n : ℕ) :
    Nonempty (RealizationCell (P7C55S.complexOf K) n ≃ Fin (K.filter fun s => s.card = n + 1).card) := by
  let g : RealizationCell (P7C55S.complexOf K) n → {s // s ∈ K.filter fun s => s.card = n + 1} := fun c =>
    ⟨c.1.1.map (Function.Embedding.subtype _), Finset.mem_filter.2 ⟨by
      obtain ⟨-, u, hu, h⟩ := c.1.2
      refine hK.2 u hu _ fun a ha => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ha
      exact h w hw, by rw [Finset.card_map]; exact c.2⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro c d h
      exact RealizationCell.ext (Finset.map_injective _ (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      have hm : (s.subtype (· ∈ K.biUnion id)).map (Function.Embedding.subtype _) = s := by
        rw [Finset.subtype_map, Finset.filter_eq_self]
        exact fun a ha => Finset.mem_biUnion.2 ⟨s, h1, ha⟩
      have hc : (s.subtype (· ∈ K.biUnion id)).card = n + 1 := by rw [← h2, ← Finset.card_map, hm]
      exact ⟨⟨⟨s.subtype (· ∈ K.biUnion id), Finset.card_pos.1 (by omega), s, h1, fun v hv => Finset.mem_subtype.1 hv⟩, hc⟩,
        Subtype.ext hm⟩
  exact ⟨(Equiv.ofBijective g hg).trans (Finset.equivFin _)⟩

end Hom

section Rank

theorem wedge_eq (k n : ℕ) : P7C55S.sphereWedgeTop (k : ℤ) n = TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin n) => k) := by
  unfold P7C55S.sphereWedgeTop
  rw [ite_eq_right (by omega), Int.toNat_natCast]

end Rank

section Order

/-- An order of a finite nonempty set in which each member after the first is adjacent to an earlier one. -/
theorem order {α : Type} [Inhabited α] [DecidableEq α] (F : Finset α) (hF : F.Nonempty) (adj : α → α → Prop)
    (hP : ∀ A ⊆ F, A.Nonempty → A ≠ F → ∃ e ∈ F, e ∉ A ∧ ∃ a ∈ A, adj a e) :
    ∃ C : ℕ → α, (∀ s, s ∈ F ↔ ∃ i < F.card, C i = s) ∧ (∀ i < F.card, ∀ j < F.card, C i = C j → i = j) ∧
      ∀ j < F.card, 0 < j → ∃ k < j, adj (C k) (C j) := by
  have key : ∀ m, 1 ≤ m → m ≤ F.card → ∃ C : ℕ → α, (∀ i < m, C i ∈ F) ∧ (∀ i < m, ∀ j < m, C i = C j → i = j) ∧
      ∀ j < m, 0 < j → ∃ k < j, adj (C k) (C j) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨a, ha⟩ := hF
      exact ⟨fun _ => a, fun _ _ => ha, fun i hi j hj _ => by omega, fun j hj h0 => by omega⟩
    | succ m hm ih =>
      intro hmc
      obtain ⟨C, h1, h2, h3⟩ := ih (by omega)
      have hcard : ((Finset.range m).image C).card = m := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        exact h2 i (by simpa using hi) j (by simpa using hj) h
      obtain ⟨e, he, heA, a, ha, hae⟩ := hP ((Finset.range m).image C)
        (by intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact h1 i (Finset.mem_range.1 hi))
        ⟨C 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm, rfl⟩⟩
        (by intro h; rw [h] at hcard; omega)
      obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.1 ha
      rw [Finset.mem_range] at hi0
      have hne : ∀ i < m, C i ≠ e := fun i hi h => heA (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, h⟩)
      have hold : ∀ i < m, Function.update C m e i = C i := fun i hi => Function.update_of_ne (by omega) _ _
      have hnew : Function.update C m e m = e := Function.update_self _ _ _
      refine ⟨Function.update C m e, fun i hi => ?_, fun i hi j hj h => ?_, fun j hj h0 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [hold i h]; exact h1 i h
        · rw [hnew]; exact he
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · rw [hold i hi', hold j hj'] at h; exact h2 i hi' j hj' h
        · rw [hold i hi', hnew] at h; exact absurd h (hne i hi')
        · rw [hold j hj', hnew] at h; exact absurd h.symm (hne j hj')
        · rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · obtain ⟨k, hk, h⟩ := h3 j hj' h0
          exact ⟨k, hk, by rw [hold k (by omega), hold j hj']; exact h⟩
        · exact ⟨i0, hi0, by rw [hold i0 hi0, hnew]; exact hae⟩
  obtain ⟨C, h1, h2, h3⟩ := key F.card (Finset.card_pos.2 hF) le_rfl
  refine ⟨C, fun s => ⟨fun hs => ?_, ?_⟩, h2, h3⟩
  · have him : (Finset.range F.card).image C = F := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact h1 i (Finset.mem_range.1 hi)
      · rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        exact h2 i (by simpa using hi) j (by simpa using hj) h
    rw [← him] at hs
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 hs
    exact ⟨i, Finset.mem_range.1 hi, h⟩
  · rintro ⟨i, hi, rfl⟩; exact h1 i hi

end Order

section Shell

variable {V : Type} [LinearOrder V]

/-- A complex with a path-connected realization is not the union of two nonempty parts on disjoint vertex sets. -/
theorem no_sep {L : Finset (Finset V)} (hL : IsComplex L) (hpc : PathConnectedSpace (S9Top.R L)) (U : Finset V)
    (hU : ∀ s ∈ L, s ⊆ U ∨ Disjoint s U) (a b : V) (ha : {a} ∈ L) (haU : a ∈ U) (hb : {b} ∈ L) (hbU : b ∉ U) : False := by
  have c1 : IsComplex (L.filter (· ⊆ U)) := ⟨Finset.mem_filter.2 ⟨hL.1, Finset.empty_subset _⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hL.2 s (Finset.mem_filter.1 hs).1 t ht, ht.trans (Finset.mem_filter.1 hs).2⟩⟩
  have c2 : IsComplex (L.filter (Disjoint · U)) := ⟨Finset.mem_filter.2 ⟨hL.1, Finset.disjoint_empty_left _⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hL.2 s (Finset.mem_filter.1 hs).1 t ht, (Finset.mem_filter.1 hs).2.mono_left ht⟩⟩
  have z1 := S9Top.R_closed hL c1
  have z2 := S9Top.R_closed hL c2
  have hcompl : {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))}ᶜ =
      {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (Disjoint · U))} := by
    ext x
    obtain ⟨h0, s, hs, hz, h1⟩ := (S9Top.mem_R_iff hL _).1 x.2
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
    constructor
    · intro h
      refine (S9Top.mem_R_iff c2 _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, ?_⟩, hz, h1⟩
      refine (hU s hs).resolve_left fun h' => h ?_
      exact (S9Top.mem_R_iff c1 _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, h'⟩, hz, h1⟩
    · intro h h'
      obtain ⟨-, s1, hs1, hz1, -⟩ := (S9Top.mem_R_iff c1 _).1 h'
      obtain ⟨-, s2, hs2, hz2, -⟩ := (S9Top.mem_R_iff c2 _).1 h
      obtain ⟨v, hv⟩ := hne
      have v1 := (Finset.mem_filter.1 hs1).2 ((hz1 v).1 ((hz v).2 hv))
      exact Finset.disjoint_left.1 (Finset.mem_filter.1 hs2).2 ((hz2 v).1 ((hz v).2 hv)) v1
  have hclopen : IsClopen {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))} :=
    ⟨z1, by rw [← isClosed_compl_iff, hcompl]; exact z2⟩
  have pt (v : V) (M : Finset (Finset V)) (hv : {v} ∈ M) : (Pi.single v 1 : V → ℝ) ∈ P5C511S.Realization M := by
    refine ⟨fun a => ?_, {v}, hv, fun a ha => ?_, by simp⟩
    · by_cases h : a = v
      · subst h; simp
      · simp [h]
    · simp [Finset.notMem_singleton.1 ha]
  rcases isClopen_iff.1 hclopen with h | h
  · have : (⟨_, pt a L ha⟩ : S9Top.R L) ∈ {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))} :=
      pt a _ (Finset.mem_filter.2 ⟨ha, by simpa using haU⟩)
    rw [h] at this; exact this
  · have : (⟨_, pt b L hb⟩ : S9Top.R L) ∈ {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))}ᶜ := by
      rw [hcompl]
      exact pt b _ (Finset.mem_filter.2 ⟨hb, by simpa using hbU⟩)
    rw [h] at this; exact this trivial

theorem erase_of_card {a e : Finset V} {k : ℕ} (ha : a.card = k + 1) (he : e.card = k + 1) (hne : a ≠ e)
    (h : k ≤ (a ∩ e).card) : ∃ x ∈ e, a ∩ e = e.erase x := by
  have h1 : a ∩ e ⊂ e := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun h' => hne ?_⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_right.1 h') (by omega)).symm
  obtain ⟨x, hx, hxn⟩ := Finset.exists_of_ssubset h1
  refine ⟨x, hx, Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_erase.2 ⟨?_, h1.1 hy⟩) ?_⟩
  · rintro rfl; exact hxn hy
  · rw [Finset.card_erase_of_mem hx]; omega

/-- A complex of dimension `k ≤ 1` is shellable, if for `k = 1` it is path-connected. -/
theorem shell_low {L : Finset (Finset V)} (hL : IsComplex L) (k : ℕ) (hk : k ≤ 1) (hd : ∀ s ∈ L, s.card ≤ k + 1)
    (hex : ∃ s ∈ L, s.card = k + 1) (hpc : k = 1 → PathConnectedSpace (S9Top.R L)) :
    F1.dim L = k ∧ ∃ (t : ℕ) (C : ℕ → Finset V), SHL.IsShelling L t C := by
  have hdim : F1.dim L = k := by
    unfold F1.dim
    obtain ⟨s, hs, hc⟩ := hex
    have h1 := Finset.le_sup (f := Finset.card) hs
    have h2 : L.sup Finset.card ≤ k + 1 := Finset.sup_le hd
    omega
  refine ⟨hdim, ?_⟩
  let F := L.filter fun s => s.card = k + 1
  have hF : F.Nonempty := by obtain ⟨s, hs, hc⟩ := hex; exact ⟨s, Finset.mem_filter.2 ⟨hs, hc⟩⟩
  have small (s : Finset V) (hs : s ∈ L) (hn : s.card ≠ k + 1) (hne : s ≠ ∅) : k = 1 ∧ ∃ v, s = {v} := by
    have := hd s hs
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    exact ⟨by omega, Finset.card_eq_one.1 (by omega)⟩
  obtain ⟨C, h1, h2, h3⟩ := order F hF (fun a e => k ≤ (a ∩ e).card) (by
    intro A hA hAne hAF
    obtain ⟨e, he, heA⟩ : ∃ e ∈ F, e ∉ A := by
      by_contra h
      push Not at h
      exact hAF (Finset.Subset.antisymm hA h)
    by_contra hcon
    push Not at hcon
    have hk1 : k = 1 := by
      obtain ⟨a, ha⟩ := hAne
      have := hcon e he heA a ha
      omega
    subst hk1
    have hdis : ∀ e ∈ F, e ∉ A → Disjoint e (A.biUnion id) := by
      intro e he heA
      rw [Finset.disjoint_biUnion_right]
      intro a ha
      have := hcon e he heA a ha
      rw [disjoint_comm, Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      exact Nat.lt_one_iff.1 this
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨haL, hac⟩ := Finset.mem_filter.1 (hA ha)
    obtain ⟨heL, hec⟩ := Finset.mem_filter.1 he
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < a.card by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
    refine no_sep hL (hpc rfl) (A.biUnion id) (fun s hs => ?_) v w (hL.2 a haL _ (by simpa using hv))
      (Finset.mem_biUnion.2 ⟨a, ha, hv⟩) (hL.2 e heL _ (by simpa using hw)) (Finset.disjoint_left.1 (hdis e he heA) hw)
    by_cases hsc : s.card = 1 + 1
    · by_cases hsA : s ∈ A
      · exact Or.inl fun x hx => Finset.mem_biUnion.2 ⟨s, hsA, hx⟩
      · exact Or.inr (hdis s (Finset.mem_filter.2 ⟨hs, hsc⟩) hsA)
    · by_cases hs0 : s = ∅
      · subst hs0; exact Or.inl (Finset.empty_subset _)
      · obtain ⟨-, u, rfl⟩ := small s hs hsc hs0
        by_cases hu : u ∈ A.biUnion id
        · exact Or.inl (Finset.singleton_subset_iff.2 hu)
        · exact Or.inr (Finset.disjoint_singleton_left.2 hu))
  have hC (i : ℕ) (hi : i < F.card) : C i ∈ L ∧ (C i).card = k + 1 := Finset.mem_filter.1 ((h1 _).2 ⟨i, hi, rfl⟩)
  refine ⟨F.card, C, Finset.card_pos.2 hF, fun s => ⟨fun hs => ?_, ?_⟩, fun i hi => ?_, fun i j hij hj => ?_⟩
  · by_cases hsc : s.card = k + 1
    · obtain ⟨i, hi, h⟩ := (h1 s).1 (Finset.mem_filter.2 ⟨hs, hsc⟩)
      exact ⟨i, hi, h ▸ subset_rfl⟩
    · by_cases hs0 : s = ∅
      · exact ⟨0, Finset.card_pos.2 hF, hs0 ▸ Finset.empty_subset _⟩
      · obtain ⟨rfl, v, rfl⟩ := small s hs hsc hs0
        by_contra hcon
        push Not at hcon
        obtain ⟨a, ha⟩ := hF
        obtain ⟨haL, hac⟩ := Finset.mem_filter.1 ha
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < a.card by omega)
        have hno : ∀ s ∈ L, s.card = 1 + 1 → v ∉ s := by
          intro s hs hc hv
          obtain ⟨i, hi, h⟩ := (h1 s).1 (Finset.mem_filter.2 ⟨hs, hc⟩)
          exact hcon i hi (Finset.singleton_subset_iff.2 (h ▸ hv))
        refine no_sep hL (hpc rfl) {v} (fun s hs' => ?_) v w hs (Finset.mem_singleton_self v)
          (hL.2 a haL _ (Finset.singleton_subset_iff.2 hw)) (fun h => hno a haL hac (Finset.mem_singleton.1 h ▸ hw))
        by_cases hsc' : s.card = 1 + 1
        · exact Or.inr (Finset.disjoint_singleton_right.2 (hno s hs' hsc'))
        · by_cases hs0' : s = ∅
          · subst hs0'; exact Or.inl (Finset.empty_subset _)
          · obtain ⟨-, u, rfl⟩ := small s hs' hsc' hs0'
            by_cases huv : u = v
            · exact Or.inl (by rw [huv])
            · exact Or.inr (by simpa using huv)
  · rintro ⟨i, hi, h⟩; exact hL.2 _ (hC i hi).1 _ h
  · rw [hdim, (hC i hi).2]; push_cast; rfl
  · have hne : C i ≠ C j := fun h => by have := h2 i (by omega) j hj h; omega
    refine ⟨hne, ?_⟩
    by_cases hcard : k ≤ (C i ∩ C j).card
    · exact ⟨i, hij, Finset.inter_subset_left, erase_of_card (hC i (by omega)).2 (hC j hj).2 hne hcard⟩
    · obtain ⟨l, hl, hadj⟩ := h3 j hj (by omega)
      have h0 : C i ∩ C j = ∅ := Finset.card_eq_zero.1 (by omega)
      refine ⟨l, hl, h0 ▸ Finset.empty_subset _, erase_of_card (hC l (by omega)).2 (hC j hj).2 (fun h => ?_) hadj⟩
      have := h2 l (by omega) j hj h; omega

/-- A complex of dimension `k ≤ 1`, path-connected if `k = 1`, is a wedge of spheres of dimension `k`. -/
theorem wedge_low {L : Finset (Finset V)} (hL : IsComplex L) (k : ℕ) (hk : k ≤ 1) (hd : ∀ s ∈ L, s.card ≤ k + 1)
    (hex : ∃ s ∈ L, s.card = k + 1) (hpc : k = 1 → PathConnectedSpace (S9Top.R L)) :
    ∃ n : ℕ, Nonempty (S9Top.R L ≃ₕ P7C55S.SphereWedge (k : ℤ) n) := by
  obtain ⟨hdim, t, C, hS⟩ := shell_low hL k hk hd hex hpc
  obtain ⟨e⟩ := HXP7C55SAux.wedge_from_shelling L t C hS (by omega)
  rw [hdim] at e
  exact ⟨_, ⟨(S9Top.realHomeo hL).symm.toHomotopyEquiv.trans e⟩⟩

end Shell

end SkelH
