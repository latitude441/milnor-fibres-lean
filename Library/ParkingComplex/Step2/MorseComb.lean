/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step2.Defs

@[expose] public section

/-!
# Acyclic matchings: a level function, and the matching of a shelling

HAND PROOF. (1) Let `M` be an acyclic matching. A gradient step from a pair `p` to a pair `q` is a
directed path of the modified Hasse diagram from the upper face of `p` to that of `q`
(`transGen_of_step`). Let `r(x)` be the number of the faces that a directed path from `x` reaches.
Along a step the reachable set becomes smaller, because the diagram has no directed cycle; so `r` is
a level function (`morseLevelProp`).

(2) Let the faces of `Δ` be partitioned into intervals `[R_i, F_i]` with a rank as in a shelling. In
each interval with `R_i ≠ F_i` choose the least vertex `c_i` of `F_i ∖ R_i` and pair `x ∖ c_i` with
`x ∪ c_i`. Each face is in one interval, so this is a matching, and its critical faces are the `F_i`
with `R_i = F_i` (`toggle_critical`). It is acyclic: along an edge of the modified diagram the rank
of the interval becomes smaller, or the edge stays in the interval and the number `|G| + (0 if c_i ∈
G, else 2)` becomes smaller (`edge_step`). So no directed path returns to its start.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F2.MorseComb

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- Internal: two pairs of a matching that share a face of `Δ` are equal. -/
theorem pair_eq_of_share {Δ : Finset (Finset V)} {M : Finset (Finset V × Finset V)} (hM : IsMatching Δ M)
    {x : Finset V} (hx : x ∈ Δ) {a b : Finset V × Finset V} (ha : a ∈ M) (hb : b ∈ M)
    (hax : a.1 = x ∨ a.2 = x) (hbx : b.1 = x ∨ b.2 = x) : a = b :=
  Finset.card_le_one.mp (hM.2 x hx) a (Finset.mem_filter.mpr ⟨ha, hax⟩) b
    (Finset.mem_filter.mpr ⟨hb, hbx⟩)

/-- Internal (suggested): a gradient step is a path of the modified Hasse diagram. -/
theorem transGen_of_step (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) (hM : IsMatching Δ M)
    (p q : Finset V × Finset V) (hp : p ∈ M) (hq : q ∈ M) (hne : q ≠ p) (hcov : IsCover q.1 p.2) :
    Relation.TransGen (HasseEdge Δ M) p.2 q.2 := by
  obtain ⟨-, hp2, -⟩ := hM.1 p hp
  obtain ⟨hq1, hq2, hqc⟩ := hM.1 q hq
  have hnot : (q.1, p.2) ∉ M := by
    intro hmem
    have h1 : p = (q.1, p.2) := pair_eq_of_share hM hp2 hp hmem (Or.inr rfl) (Or.inr rfl)
    have h2 : q = p := pair_eq_of_share hM hq1 hq hp (Or.inl rfl) (Or.inl (by rw [h1]))
    exact hne h2
  have e1 : HasseEdge Δ M p.2 q.1 := ⟨hp2, hq1, Or.inr ⟨hcov, hnot⟩⟩
  have e2 : HasseEdge Δ M q.1 q.2 := ⟨hq1, hq2, Or.inl ⟨hqc, by simpa using hq⟩⟩
  exact Relation.TransGen.tail (Relation.TransGen.single e1) e2

theorem morseLevelProp : MorseLevelProp V := by
  intro Δ M hM hacyc
  classical
  refine ⟨fun x => (Δ.filter (fun y => Relation.TransGen (HasseEdge Δ M) x y)).card, ?_⟩
  intro p hp q hq hne hcov
  have hpq : Relation.TransGen (HasseEdge Δ M) p.2 q.2 := transGen_of_step Δ M hM p q hp hq hne hcov
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q.2, Finset.mem_filter.mpr ⟨(hM.1 q hq).2.1, hpq⟩, ?_⟩
    intro h
    exact hacyc q.2 (Finset.mem_filter.mp h).2
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hpq.trans hy.2⟩

section Shell

variable {ι : Type*}

/-- Internal: the toggle matching of the intervals `[R i, F i]`, `i ∈ I`, `R i ≠ F i`, for a choice `c` of toggle
vertices: the pairs `(G, insert (c i) G)` with `R i ⊆ G`, `insert (c i) G ⊆ F i`, `c i ∉ G`. -/
noncomputable def toggleMatching (Δ : Finset (Finset V)) (I : Finset ι) (F R : ι → Finset V) (c : ι → V) :
    Finset (Finset V × Finset V) := by
  classical
  exact (Δ ×ˢ Δ).filter (fun p => ∃ i ∈ I, R i ≠ F i ∧ R i ⊆ p.1 ∧ p.2 ⊆ F i ∧ c i ∉ p.1 ∧
    p.2 = insert (c i) p.1)

/-- Internal: the potential of a face `G` in the interval `i` (toggle vertex `c i`). -/
def pot (c : ι → V) (i : ι) (G : Finset V) : ℕ :=
  G.card + if c i ∈ G then 0 else 2

/-- Internal: the toggle vertex, the least vertex of `F i \ R i` (any vertex when that set is empty). -/
noncomputable def toggleVertex [Nonempty V] (F R : ι → Finset V) (i : ι) : V :=
  if h : (F i \ R i).Nonempty then (F i \ R i).min' h else Classical.arbitrary V

variable {Δ : Finset (Finset V)} {I : Finset ι} {F R : ι → Finset V} {rk : ι → ℕ} {c : ι → V}

theorem mem_toggleMatching {p : Finset V × Finset V} :
    p ∈ toggleMatching Δ I F R c ↔ p.1 ∈ Δ ∧ p.2 ∈ Δ ∧
      ∃ i ∈ I, R i ≠ F i ∧ R i ⊆ p.1 ∧ p.2 ⊆ F i ∧ c i ∉ p.1 ∧ p.2 = insert (c i) p.1 := by
  unfold toggleMatching
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

theorem toggleVertex_mem [Nonempty V] (hS : ShellingPartition Δ I F R rk) {i : ι} (hi : i ∈ I)
    (hne : R i ≠ F i) : toggleVertex F R i ∈ F i ∧ toggleVertex F R i ∉ R i := by
  have hne' : (F i \ R i).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm (hS.sub i hi) h))
  have hmem : toggleVertex F R i ∈ F i \ R i := by
    unfold toggleVertex
    rw [dite_eq_left hne']
    exact Finset.min'_mem _ _
  exact Finset.mem_sdiff.mp hmem

section Hyp

variable (hS : ShellingPartition Δ I F R rk) (hc : ∀ i ∈ I, R i ≠ F i → c i ∈ F i ∧ c i ∉ R i)

include hS

omit hS in
/-- Internal: both faces of a toggle pair lie in its interval. -/
theorem pair_spec {p : Finset V × Finset V} (hp : p ∈ toggleMatching Δ I F R c) :
    ∃ i ∈ I, R i ≠ F i ∧ (R i ⊆ p.1 ∧ p.1 ⊆ F i) ∧ (R i ⊆ p.2 ∧ p.2 ⊆ F i) ∧ c i ∉ p.1 ∧
      p.2 = insert (c i) p.1 := by
  obtain ⟨-, -, i, hi, hne, hR1, hF2, hc1, heq⟩ := mem_toggleMatching.mp hp
  have h12 : p.1 ⊆ p.2 := by rw [heq]; exact Finset.subset_insert _ _
  exact ⟨i, hi, hne, ⟨hR1, h12.trans hF2⟩, ⟨hR1.trans h12, hF2⟩, hc1, heq⟩

omit hS in
/-- Internal: a toggle pair through `x` is `(x \ {v}, x ∪ {v})`. -/
theorem pair_eq_toggle {v : V} {p : Finset V × Finset V} {x : Finset V} (hv : v ∉ p.1)
    (h2 : p.2 = insert v p.1) (hx : p.1 = x ∨ p.2 = x) : p = (x.erase v, insert v x) := by
  obtain ⟨a, b⟩ := p
  simp only at hv h2 hx ⊢
  subst h2
  rcases hx with rfl | rfl
  · rw [Finset.erase_eq_of_notMem hv]
  · rw [Finset.erase_insert hv, Finset.insert_idem]

include hc in
/-- Internal: every face `x` of an interval `i` with `R i ≠ F i` lies in the toggle pair
`(x \ {c i}, x ∪ {c i})`. -/
theorem toggle_mem {i : ι} (hi : i ∈ I) (hne : R i ≠ F i) {x : Finset V} (hRx : R i ⊆ x)
    (hxF : x ⊆ F i) : (x.erase (c i), insert (c i) x) ∈ toggleMatching Δ I F R c := by
  obtain ⟨hcF, hcR⟩ := hc i hi hne
  have hR' : R i ⊆ x.erase (c i) := fun a ha =>
    Finset.mem_erase.mpr ⟨fun h => hcR (h ▸ ha), hRx ha⟩
  have hF' : insert (c i) x ⊆ F i := Finset.insert_subset hcF hxF
  rw [mem_toggleMatching]
  exact ⟨hS.mem i hi _ hR' ((Finset.erase_subset _ _).trans hxF),
    hS.mem i hi _ (hRx.trans (Finset.subset_insert _ _)) hF', i, hi, hne, hR', hF',
    Finset.notMem_erase _ _, Finset.insert_erase_eq_insert.symm⟩

/-- Internal: the toggle matching is a matching. -/
theorem toggle_isMatching : IsMatching Δ (toggleMatching Δ I F R c) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, i, -, -, -, -, hci, heq⟩ := mem_toggleMatching.mp hp
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [heq]; exact Finset.subset_insert _ _
    · rw [heq, Finset.card_insert_of_notMem hci]
  · rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨i, hi, -, ⟨hRa1, hFa1⟩, ⟨hRa2, hFa2⟩, hca, hea⟩ := pair_spec ha.1
    obtain ⟨j, hj, -, ⟨hRb1, hFb1⟩, ⟨hRb2, hFb2⟩, hcb, heb⟩ := pair_spec hb.1
    have hxi : R i ⊆ x ∧ x ⊆ F i := by
      rcases ha.2 with h | h
      · rw [← h]; exact ⟨hRa1, hFa1⟩
      · rw [← h]; exact ⟨hRa2, hFa2⟩
    have hxj : R j ⊆ x ∧ x ⊆ F j := by
      rcases hb.2 with h | h
      · rw [← h]; exact ⟨hRb1, hFb1⟩
      · rw [← h]; exact ⟨hRb2, hFb2⟩
    have hij : i = j := hS.unique i hi j hj x hxi.1 hxi.2 hxj.1 hxj.2
    subst hij
    rw [pair_eq_toggle hca hea ha.2, pair_eq_toggle hcb heb hb.2]

include hc in
/-- Internal: the critical faces of the toggle matching are the `F i` with `R i = F i`. -/
theorem toggle_critical :
    critical Δ (toggleMatching Δ I F R c) = (I.filter (fun i => R i = F i)).image F := by
  ext x
  rw [critical, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, hcrit⟩
    obtain ⟨i, hi, hRx, hxF⟩ := hS.cover x hx
    by_cases hRF : R i = F i
    · refine ⟨i, Finset.mem_filter.mpr ⟨hi, hRF⟩, ?_⟩
      exact Finset.Subset.antisymm (by rw [← hRF]; exact hRx) hxF
    · exfalso
      obtain ⟨h1, h2⟩ := hcrit _ (toggle_mem hS hc hi hRF hRx hxF)
      by_cases hcx : c i ∈ x
      · exact h2 (Finset.insert_eq_of_mem hcx)
      · exact h1 (Finset.erase_eq_of_notMem hcx)
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hi, hRF⟩ := Finset.mem_filter.mp hi
    refine ⟨hS.mem i hi _ (hS.sub i hi) subset_rfl, ?_⟩
    intro p hp
    obtain ⟨j, hj, hne, ⟨hR1, hF1⟩, ⟨hR2, hF2⟩, -, -⟩ := pair_spec hp
    constructor
    · intro h1
      have hij : i = j := hS.unique i hi j hj (F i) (hS.sub i hi) subset_rfl (h1 ▸ hR1) (h1 ▸ hF1)
      subst hij
      exact hne hRF
    · intro h2
      have hij : i = j := hS.unique i hi j hj (F i) (hS.sub i hi) subset_rfl (h2 ▸ hR2) (h2 ▸ hF2)
      subst hij
      exact hne hRF

include hc in
/-- Internal: along one edge of the modified Hasse diagram of the toggle matching, the rank of the interval drops,
or the edge stays in its interval and the potential drops. -/
theorem edge_step {x y : Finset V} (h : HasseEdge Δ (toggleMatching Δ I F R c) x y) {i : ι} (hi : i ∈ I)
    (hRx : R i ⊆ x) (hxF : x ⊆ F i) {j : ι} (hj : j ∈ I) (hRy : R j ⊆ y) (hyF : y ⊆ F j) :
    rk j < rk i ∨ (j = i ∧ pot c i y < pot c i x) := by
  obtain ⟨-, -, (⟨-, hm⟩ | ⟨hcov, hm⟩)⟩ := h
  ·
    obtain ⟨k, hk, -, ⟨hR1, hF1⟩, ⟨hR2, hF2⟩, hck, heq⟩ := pair_spec hm
    have hki : k = i := hS.unique k hk i hi x hR1 hF1 hRx hxF
    have hkj : k = j := hS.unique k hk j hj y hR2 hF2 hRy hyF
    subst hki
    subst hkj
    refine Or.inr ⟨rfl, ?_⟩
    simp only at heq hck
    rw [heq]
    unfold pot
    rw [Finset.card_insert_of_notMem hck, ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right hck]
    omega
  ·
    obtain ⟨hyx, hcard⟩ := hcov
    obtain ⟨u, hux, huy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := y) (t := x) (by omega)
    have hsub : y ⊆ x.erase u := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => huy (h ▸ ha), hyx ha⟩
    have hyeq : y = x.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hux]; omega)
    subst hyeq
    by_cases huR : u ∈ R i
    · exact Or.inl (hS.drop i hi j hj x hRx hxF u huR hRy hyF)
    · have hRy' : R i ⊆ x.erase u := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => huR (h ▸ ha), hRx ha⟩
      have hji : j = i := hS.unique j hj i hi _ hRy hyF hRy' ((Finset.erase_subset _ _).trans hxF)
      refine Or.inr ⟨hji, ?_⟩
      have huc : u ≠ c i := by
        intro huc
        subst huc
        by_cases hRF : R i = F i
        · exact huR (by rw [hRF]; exact hxF hux)
        · have hmem := toggle_mem hS hc hi hRF hRx hxF
          rw [Finset.insert_eq_of_mem hux] at hmem
          exact hm hmem
      have hmem : (c i ∈ x.erase u ↔ c i ∈ x) := by
        rw [Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨Ne.symm huc, h⟩⟩
      unfold pot
      by_cases hcx : c i ∈ x
      · rw [ite_eq_left hcx, ite_eq_left (hmem.mpr hcx)]
        omega
      · rw [ite_eq_right hcx, ite_eq_right (fun h => hcx (hmem.mp h))]
        omega

include hc in
/-- Internal: the same along every directed path. -/
theorem path_step {x y : Finset V} (h : Relation.TransGen (HasseEdge Δ (toggleMatching Δ I F R c)) x y) :
    ∀ i ∈ I, R i ⊆ x → x ⊆ F i → ∀ j ∈ I, R j ⊆ y → y ⊆ F j →
      rk j < rk i ∨ (j = i ∧ pot c i y < pot c i x) := by
  induction h with
  | single h =>
    intro i hi hRx hxF j hj hRy hyF
    exact edge_step hS hc h hi hRx hxF hj hRy hyF
  | @tail y z _ hyz ih =>
    intro i hi hRx hxF k hk hRz hzF
    obtain ⟨j, hj, hRy, hyF⟩ := hS.cover y hyz.1
    rcases ih i hi hRx hxF j hj hRy hyF with h1 | ⟨rfl, h1⟩ <;>
      rcases edge_step hS hc hyz hj hRy hyF hk hRz hzF with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨rfl, by omega⟩

include hc in
/-- Internal: the toggle matching is acyclic. -/
theorem toggle_isAcyclic : IsAcyclic Δ (toggleMatching Δ I F R c) := by
  intro x hx
  have hxΔ : x ∈ Δ := by
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hx
    exact hb.1
  obtain ⟨i, hi, hRx, hxF⟩ := hS.cover x hxΔ
  rcases path_step hS hc hx i hi hRx hxF i hi hRx hxF with h | ⟨-, h⟩
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

end Hyp

theorem shellMatchProp (ι : Type*) : ShellMatchProp V ι := by
  intro Δ I F R rk _hΔ hS
  rcases isEmpty_or_nonempty V with hV | hV
  ·
    have hall : ∀ s : Finset V, s = ∅ := fun s => Finset.eq_empty_of_isEmpty s
    refine ⟨∅, ⟨fun p hp => absurd hp (Finset.notMem_empty p), fun x _ => by simp⟩, ?_, ?_⟩
    · intro x hx
      have hno : ∀ a b : Finset V, ¬ HasseEdge Δ ∅ a b := by
        rintro a b ⟨-, -, (⟨-, h⟩ | ⟨⟨-, h⟩, -⟩)⟩
        · exact Finset.notMem_empty _ h
        · rw [hall a, hall b] at h
          simp at h
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hx
      exact hno _ _ hb
    · ext x
      rw [critical, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hx, -⟩
        obtain ⟨i, hi, -, -⟩ := hS.cover _ hx
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (hall _).trans (hall _).symm⟩, (hall _).trans (hall _).symm⟩
      · rintro ⟨i, hi, -⟩
        have hi' := (Finset.mem_filter.mp hi).1
        refine ⟨?_, fun p hp => absurd hp (Finset.notMem_empty p)⟩
        have hRi := hS.mem i hi' (R i) subset_rfl (hS.sub i hi')
        rwa [hall (R i), ← hall x] at hRi
  · have := hV
    exact ⟨toggleMatching Δ I F R (toggleVertex F R), toggle_isMatching hS,
      toggle_isAcyclic hS (fun i hi hne => toggleVertex_mem hS hi hne),
      toggle_critical hS (fun i hi hne => toggleVertex_mem hS hi hne)⟩

end Shell

end F2.MorseComb
