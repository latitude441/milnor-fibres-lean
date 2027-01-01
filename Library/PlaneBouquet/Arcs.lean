/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WedgeFromShelling
public import Library.MilnorTools.PathConnOfNull

@[expose] public section

/-!
# A connected space that is a finite union of arcs is a bouquet of circles

STATEMENT (`arcs_bouquet`). Let `E` be a connected Hausdorff space and `γ_j : [0, 1] → E`, `j ∈ J`, finitely many arcs (at least one) that cover `E`. Assume: if `γ_j t = γ_j' t'` then `(j, t) = (j', t')`
or both `t, t'` are in `{0, 1}`; the two ends of an arc are different; two different arcs do not have the same pair of ends. Then `E` is homotopy equivalent to a wedge of finitely many circles.

HAND PROOF. Let `V` be the set of the ends and `K` the simplicial complex of dimension 1 on `V` whose edges are the pairs of ends. The map `(j, t) ↦ (1 - t) γ_j(0) + t γ_j(1)` from `J × [0, 1]` to the realization of `K`
and the map `(j, t) ↦ γ_j t` to `E` identify the same pairs of points, and both are surjective maps from a compact space to a Hausdorff space; so `E` is homeomorphic to the realization. `E` is connected, so for each
decomposition of the set of edges in two nonempty parts there are two edges, one of each part, with a common end; otherwise `E` is the union of two disjoint nonempty closed sets. So the edges have an order in
which each edge after the first one meets an earlier edge. Such an order is a shelling of `K`, because two different edges have at most one common vertex. A shellable complex is homotopy equivalent to a
wedge of spheres of its dimension (`P3T95H.wedge_from_shelling` of the library).
-/

noncomputable section
open Set Topology unitInterval

namespace WLevel

/-- an order of a connected set of edges -/
theorem order {J V : Type} [Fintype J] [DecidableEq V] [DecidableEq J] [Nonempty J] (F : J → Finset V)
    (hc : ∀ A : Finset J, A.Nonempty → Aᶜ.Nonempty → ∃ a ∈ A, ∃ b ∈ Aᶜ, (F a ∩ F b).Nonempty) :
    ∃ l : List J, l.Nodup ∧ (∀ j, j ∈ l) ∧ ∀ i (h : i < l.length), 0 < i → ∃ k, ∃ hk : k < i, (F (l[k]) ∩ F (l[i])).Nonempty := by
  have key : ∀ n, n + 1 ≤ Fintype.card J → ∃ l : List J, l.length = n + 1 ∧ l.Nodup ∧ ∀ i (h : i < l.length), 0 < i → ∃ k, ∃ hk : k < i, (F (l[k]) ∩ F (l[i])).Nonempty := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[Classical.arbitrary J], rfl, List.nodup_singleton _, fun i h h0 => by simp at h; omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨l, h1, h2, h3⟩ := ih (by omega)
      have hcard : l.toFinset.card = n + 1 := by rw [List.toFinset_card_of_nodup h2, h1]
      obtain ⟨a, ha, b, hb, hab⟩ := hc l.toFinset (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by rw [Finset.card_compl]; omega))
      rw [Finset.mem_compl, List.mem_toFinset] at hb
      rw [List.mem_toFinset] at ha
      refine ⟨l ++ [b], by simp [h1], ?_, fun i h h0 => ?_⟩
      · rw [List.nodup_append]; exact ⟨h2, List.nodup_singleton b, fun x hx y hy => by rw [List.mem_singleton.1 hy]; exact fun e => hb (e ▸ hx)⟩
      · by_cases hi : i < l.length
        · obtain ⟨k, hk, h4⟩ := h3 i hi h0
          exact ⟨k, hk, by rwa [List.getElem_append_left (by omega), List.getElem_append_left hi]⟩
        · have hi' : i = l.length := by simp at h; omega
          obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem ha
          refine ⟨k, by omega, ?_⟩
          rw [List.getElem_append_left hk, hk']
          simpa [hi'] using hab
  obtain ⟨l, h1, h2, h3⟩ := key (Fintype.card J - 1) (by have := Fintype.card_pos (α := J); omega)
  refine ⟨l, h2, fun j => ?_, h3⟩
  have h4 : l.toFinset = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (by rw [List.toFinset_card_of_nodup h2, h1]; have := Fintype.card_pos (α := J); omega)
  rw [← List.mem_toFinset, h4]; exact Finset.mem_univ j

/-- the complex of a set of edges -/
def cx {J V : Type} [Fintype J] [DecidableEq V] (F : J → Finset V) : Finset (Finset V) := Finset.univ.biUnion fun j => (F j).powerset

theorem mem_cx {J V : Type} [Fintype J] [DecidableEq V] {F : J → Finset V} {s : Finset V} : s ∈ cx F ↔ ∃ j, s ⊆ F j := by simp [cx]

theorem cx_complex {J V : Type} [Fintype J] [DecidableEq V] [Nonempty J] (F : J → Finset V) : F1.IsComplex (cx F) :=
  ⟨mem_cx.2 ⟨Classical.arbitrary J, Finset.empty_subset _⟩, fun _ hs _ ht => by
    obtain ⟨j, hj⟩ := mem_cx.1 hs
    exact mem_cx.2 ⟨j, ht.trans hj⟩⟩

theorem cx_dim {J V : Type} [Fintype J] [DecidableEq V] [Nonempty J] (F : J → Finset V) (h2 : ∀ j, (F j).card = 2) : F1.dim (cx F) = 1 := by
  have h : (cx F).sup Finset.card = 2 := by
    refine le_antisymm (Finset.sup_le fun s hs => ?_) ?_
    · obtain ⟨j, hj⟩ := mem_cx.1 hs
      rw [← h2 j]; exact Finset.card_le_card hj
    · rw [← h2 (Classical.arbitrary J)]
      exact Finset.le_sup (f := Finset.card) (mem_cx.2 ⟨Classical.arbitrary J, subset_rfl⟩)
  unfold F1.dim
  rw [h]; norm_num

theorem shell_wedge {J V : Type} [Fintype J] [DecidableEq J] [LinearOrder V] [Nonempty J] (F : J → Finset V) (h2 : ∀ j, (F j).card = 2) (hi : Function.Injective F)
    (hc : ∀ A : Finset J, A.Nonempty → (Finset.univ \ A).Nonempty → ∃ a ∈ A, ∃ b ∉ A, (F a ∩ F b).Nonempty) :
    ∃ β : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (P3T95H.Realization (cx F)) (P3T95H.SphereWedge (1 : ℤ) β)) := by
  classical
  obtain ⟨l, l1, l2, l3⟩ := order F fun A h1 h2 => by
    obtain ⟨a, ha, b, hb, h⟩ := hc A h1 (by rwa [Finset.compl_eq_univ_sdiff] at h2)
    exact ⟨a, ha, b, Finset.mem_compl.2 hb, h⟩
  have hl : 0 < l.length := List.length_pos_of_mem (l2 (Classical.arbitrary J))
  let C : ℕ → Finset V := fun i => if h : i < l.length then F (l[i]) else ∅
  have hC : ∀ i (h : i < l.length), C i = F (l[i]) := fun i h => by simp [C, h]
  have hdim : F1.dim (cx F) = 1 := cx_dim F h2
  have hS : SHL.IsShelling (cx F) l.length C := by
    refine ⟨hl, fun S => ?_, fun i h => by rw [hC i h, h2, hdim]; norm_num, fun i j hij hj => ?_⟩
    · rw [mem_cx]
      constructor
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem (l2 j)
        exact ⟨i, hi, by rw [hC i hi, e]; exact hj⟩
      · rintro ⟨i, hi, h⟩
        rw [hC i hi] at h; exact ⟨_, h⟩
    · have hil : i < l.length := hij.trans hj
      have hne : C i ≠ C j := by
        rw [hC i hil, hC j hj]
        intro e
        have := (List.Nodup.getElem_inj_iff l1).1 (hi e); omega
      have one : ∀ k (hk : k < j), (C k ∩ C j).Nonempty → ∃ x ∈ C j, C k ∩ C j = (C j).erase x := by
        intro k hk hne'
        have hkl : k < l.length := hk.trans hj
        have hne2 : C k ≠ C j := by
          rw [hC k hkl, hC j hj]
          intro e
          have := (List.Nodup.getElem_inj_iff l1).1 (hi e); omega
        have c1 : (C k).card = 2 := by rw [hC k hkl, h2]
        have c2 : (C j).card = 2 := by rw [hC j hj, h2]
        have hlt : (C k ∩ C j).card < 2 := by
          by_contra hcon
          push Not at hcon
          have e1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := C k) (s₂ := C j)) (by rw [c1]; exact hcon)
          have e2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := C k) (s₂ := C j)) (by rw [c2]; exact hcon)
          exact hne2 (e1.symm.trans e2)
        have hd : ((C j) \ (C k ∩ C j)).card = 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, c2]
          have := Finset.card_pos.2 hne'; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hd
        have hxj : x ∈ C j \ (C k ∩ C j) := by rw [hx]; exact Finset.mem_singleton_self x
        refine ⟨x, (Finset.mem_sdiff.1 hxj).1, ?_⟩
        rw [← Finset.sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self Finset.inter_subset_right]
      refine ⟨hne, ?_⟩
      by_cases he : (C i ∩ C j).Nonempty
      · exact ⟨i, hij, Finset.inter_subset_left, one i hij he⟩
      · obtain ⟨k, hk, h⟩ := l3 j hj (by omega)
        refine ⟨k, hk, ?_, one k hk (by rwa [hC k (hk.trans hj), hC j hj])⟩
        rw [Finset.not_nonempty_iff_eq_empty.1 he]; exact Finset.empty_subset _
  have h := HXP3T95HW.wedge_from_shelling (cx F) l.length C hS (by rw [hdim]; norm_num)
  rw [hdim] at h
  exact ⟨_, h⟩

/-- the arcs with names for the ends -/
theorem arcs_named {E J V : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E] [Fintype J] [DecidableEq J] [Nonempty J] [LinearOrder V] (γ : J → C(I, E)) (hsurj : ∀ x, ∃ j t, γ j t = x)
    (hinj : ∀ j j' t t', γ j t = γ j' t' → (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)))
    (nm : V → E) (hnm : Function.Injective nm) (a b : J → V) (ha : ∀ j, nm (a j) = γ j 0) (hb : ∀ j, nm (b j) = γ j 1)
    (F : J → Finset V) (hF : ∀ j, F j = {a j, b j}) :
    ∀ A : Finset J, A.Nonempty → (Finset.univ \ A).Nonempty → ∃ i ∈ A, ∃ k ∉ A, (F i ∩ F k).Nonempty := by
  have hend : ∀ j t, t = 0 ∨ t = 1 → ∃ v ∈ F j, nm v = γ j t := by
    rintro j t (rfl | rfl)
    · exact ⟨a j, by simp [hF], ha j⟩
    · exact ⟨b j, by simp [hF], hb j⟩
  -- the connectedness of the set of edges
  intro A hA hA'
  by_contra hcon
  push Not at hcon
  have cl : ∀ B : Finset J, IsClosed (⋃ j ∈ B, range (γ j)) := fun B => B.finite_toSet.isClosed_biUnion fun j _ => (isCompact_range (γ j).continuous).isClosed
  have hd : Disjoint (⋃ j ∈ A, range (γ j)) (⋃ j ∈ Finset.univ \ A, range (γ j)) := by
    rw [Set.disjoint_left]
    intro x h3 h4
    simp only [mem_iUnion, mem_range] at h3 h4
    obtain ⟨i, hi, t, ht⟩ := h3
    obtain ⟨k, hk, t', ht'⟩ := h4
    have hk' := (Finset.mem_sdiff.1 hk).2
    rcases hinj i k t t' (ht.trans ht'.symm) with ⟨h5, -⟩ | ⟨h5, h6⟩
    · exact hk' (h5 ▸ hi)
    · obtain ⟨v, hv, hv'⟩ := hend i t h5
      obtain ⟨w, hw, hw'⟩ := hend k t' h6
      have e : v = w := hnm (by rw [hv', hw', ht, ht'])
      have := hcon i hi k hk'
      have hm : v ∈ F i ∩ F k := Finset.mem_inter.2 ⟨hv, e ▸ hw⟩
      rw [this] at hm; exact absurd hm (Finset.notMem_empty v)
  have hu : (⋃ j ∈ A, range (γ j)) ∪ (⋃ j ∈ Finset.univ \ A, range (γ j)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, t, h⟩ := hsurj x
    by_cases hj : j ∈ A
    · exact Or.inl (mem_iUnion₂.2 ⟨j, hj, t, h⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩, t, h⟩)
  have hclop : IsClopen (⋃ j ∈ A, range (γ j)) := by
    refine ⟨cl A, ?_⟩
    have : (⋃ j ∈ A, range (γ j)) = (⋃ j ∈ Finset.univ \ A, range (γ j))ᶜ := (IsCompl.of_eq hd.inter_eq hu).eq_compl
    rw [this]; exact (cl _).isOpen_compl
  rcases isClopen_iff.1 hclop with h | h
  · obtain ⟨j, hj⟩ := hA
    have : γ j 0 ∈ (⋃ j ∈ A, range (γ j)) := mem_iUnion₂.2 ⟨j, hj, 0, rfl⟩
    rw [h] at this; exact this
  · obtain ⟨j, hj⟩ := hA'
    have h3 : γ j 0 ∈ (⋃ j ∈ Finset.univ \ A, range (γ j)) := mem_iUnion₂.2 ⟨j, hj, 0, rfl⟩
    exact Set.disjoint_left.1 hd (h ▸ mem_univ _) h3

/-- the realization of the complex of the ends -/
theorem arcs_real {E J V : Type} [TopologicalSpace E] [T2Space E] [Fintype J] [Nonempty J] [LinearOrder V] (γ : J → C(I, E)) (hsurj : ∀ x, ∃ j t, γ j t = x)
    (hinj : ∀ j j' t t', γ j t = γ j' t' → (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)))
    (nm : V → E) (hnm : Function.Injective nm) (a b : J → V) (ha : ∀ j, nm (a j) = γ j 0) (hb : ∀ j, nm (b j) = γ j 1) (hab : ∀ j, a j ≠ b j)
    (F : J → Finset V) (hF : ∀ j, F j = {a j, b j}) (hFi : Function.Injective F) : Nonempty (E ≃ₜ HXP3T95HT.R (cx F)) := by
  classical
  -- the two maps from `J × I`
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let Ψ : J × I → E := fun q => γ q.1 q.2
  have hΨ : Continuous Ψ := continuous_prod_of_discrete_left.2 fun j => (γ j).continuous
  let w : J × I → V → ℝ := fun q v => (if v = a q.1 then 1 - (q.2 : ℝ) else 0) + if v = b q.1 then (q.2 : ℝ) else 0
  have hw : Continuous w := by
    refine continuous_prod_of_discrete_left.2 fun j => continuous_pi fun v => ?_
    show Continuous fun t : I => (if v = a j then 1 - (t : ℝ) else 0) + if v = b j then (t : ℝ) else 0
    split_ifs <;> fun_prop
  have wa : ∀ j t, w (j, t) (a j) = 1 - (t : ℝ) := fun j t => by simp [w, hab j]
  have wb : ∀ j t, w (j, t) (b j) = (t : ℝ) := fun j t => by simp [w, (hab j).symm]
  have wo : ∀ j t v, v ∉ F j → w (j, t) v = 0 := fun j t v hv => by
    simp only [hF, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [w, hv.1, hv.2]
  have hmem : ∀ q, w q ∈ HXP3T95HW.Coord (cx F) := fun q => by
    refine ⟨fun v => ?_, F q.1, mem_cx.2 ⟨q.1, subset_rfl⟩, fun v hv => wo q.1 q.2 v hv, ?_⟩
    · have h3 := q.2.2.1; have h4 := q.2.2.2
      simp only [w]; split_ifs <;> linarith
    · rw [hF, Finset.sum_pair (hab q.1), wa, wb]; ring
  let Φ : J × I → HXP3T95HT.R (cx F) := fun q => ⟨w q, hmem q⟩
  have hΦ : Continuous Φ := hw.subtype_mk _
  -- the same identifications
  have e1 : ∀ q q', Ψ q = Ψ q' → w q = w q' := by
    rintro ⟨j, t⟩ ⟨j', t'⟩ h
    have pt : ∀ j t, t = 0 ∨ t = 1 → ∀ v : V, w (j, t) v = if nm v = γ j t then 1 else 0 := by
      rintro j t (rfl | rfl) v
      · have : v = a j ↔ nm v = γ j 0 := ⟨fun h => h ▸ ha j, fun h => hnm (h.trans (ha j).symm)⟩
        simp [w, this]
      · have : v = b j ↔ nm v = γ j 1 := ⟨fun h => h ▸ hb j, fun h => hnm (h.trans (hb j).symm)⟩
        simp [w, this]
    rcases hinj j j' t t' h with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
    · rfl
    · funext v
      rw [pt j t h3, pt j' t' h4]
      have h' : γ j t = γ j' t' := h
      rw [h']
  have e2 : ∀ q q', w q = w q' → Ψ q = Ψ q' := by
    rintro ⟨j, t⟩ ⟨j', t'⟩ h
    -- a point of the open edge determines the edge
    have op : ∀ j t, t ≠ 0 → t ≠ 1 → ∀ v, w (j, t) v ≠ 0 ↔ v ∈ F j := fun j t h0 h1 v => by
      have p0 : (t : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
      have p1 : 1 - (t : ℝ) ≠ 0 := fun e => h1 (Subtype.ext (by show (t : ℝ) = 1; linarith))
      constructor
      · intro h3; by_contra h4; exact h3 (wo j t v h4)
      · intro h3
        rw [hF] at h3
        rcases Finset.mem_insert.1 h3 with rfl | h3
        · rw [wa]; exact p1
        · rw [Finset.mem_singleton.1 h3, wb]; exact p0
    have cl : ∀ j t, t = 0 ∨ t = 1 → ∃ u : V, nm u = γ j t ∧ ∀ v, w (j, t) v ≠ 0 ↔ v = u := by
      rintro j t (rfl | rfl)
      · exact ⟨a j, ha j, fun v => by simp [w]⟩
      · exact ⟨b j, hb j, fun v => by simp [w]⟩
    have mix : ∀ j t j' t', (t = 0 ∨ t = 1) → ¬(t' = 0 ∨ t' = 1) → w (j, t) ≠ w (j', t') := by
      intro j t j' t' h3 h4 h5
      push Not at h4
      obtain ⟨u, -, hu⟩ := cl j t h3
      have h6 := op j' t' h4.1 h4.2
      rw [← h5] at h6
      have h7 := (hu (a j')).1 ((h6 _).2 (by simp [hF]))
      have h8 := (hu (b j')).1 ((h6 _).2 (by simp [hF]))
      exact hab j' (h7.trans h8.symm)
    by_cases h3 : t = 0 ∨ t = 1
    · by_cases h4 : t' = 0 ∨ t' = 1
      · obtain ⟨u, hu, hu'⟩ := cl j t h3
        obtain ⟨v, hv, hv'⟩ := cl j' t' h4
        show γ j t = γ j' t'
        rw [← hu, ← hv, (hv' u).1 (h ▸ (hu' u).2 rfl)]
      · exact absurd h (mix _ _ _ _ h3 h4)
    · by_cases h4 : t' = 0 ∨ t' = 1
      · exact absurd h.symm (mix _ _ _ _ h4 h3)
      · push Not at h3 h4
        have hF : F j = F j' := by
          ext v
          rw [← op j t h3.1 h3.2, ← op j' t' h4.1 h4.2, h]
        obtain rfl := hFi hF
        have h5 : (t : ℝ) = t' := by rw [← wb j t, ← wb j t', h]
        rw [Subtype.ext h5]
  have hΨs : Function.Surjective Ψ := fun x => by obtain ⟨j, t, h⟩ := hsurj x; exact ⟨(j, t), h⟩
  have hΨq : IsQuotientMap Ψ := hΨ.isClosedMap.isQuotientMap hΨ hΨs
  have hΦs : Function.Surjective Φ := by
    rintro ⟨x, h0, s, hs, hz, h1⟩
    obtain ⟨j, hj⟩ := mem_cx.1 hs
    have hz' : ∀ v, v ∉ F j → x v = 0 := fun v hv => hz v fun h => hv (hj h)
    have h3 : x (a j) + x (b j) = 1 := by
      rw [← Finset.sum_pair (hab j), ← hF, ← h1]
      exact (Finset.sum_subset hj fun v _ hv => hz v hv).symm
    refine ⟨(j, ⟨x (b j), h0 _, by linarith [h0 (a j)]⟩), Subtype.ext (funext fun v => ?_)⟩
    show w _ v = x v
    by_cases hv : v ∈ F j
    · rw [hF] at hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [wa]; show 1 - x (b j) = _; linarith
      · rw [Finset.mem_singleton.1 hv, wb]
    · rw [wo _ _ v hv, hz' v hv]
  let Φc : C(J × I, HXP3T95HT.R (cx F)) := ⟨Φ, hΦ⟩
  let Ψc : C(J × I, E) := ⟨Ψ, hΨ⟩
  have hfac : ∀ q q', Ψc q = Ψc q' → Φc q = Φc q' := fun q q' h => Subtype.ext (e1 q q' h)
  have hΨq' : IsQuotientMap Ψc := hΨq
  let f : C(E, HXP3T95HT.R (cx F)) := hΨq'.lift Φc hfac
  have hf : ∀ q, f (Ψ q) = Φ q := fun q => congrFun (congrArg DFunLike.coe (hΨq'.lift_comp Φc hfac)) q
  have hfb : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨q, rfl⟩ := hΨs x
      obtain ⟨q', rfl⟩ := hΨs y
      rw [hf, hf] at h
      exact e2 q q' (congrArg Subtype.val h)
    · intro y
      obtain ⟨q, rfl⟩ := hΦs y
      exact ⟨Ψ q, hf q⟩
  have : CompactSpace E := ⟨by rw [← hΨs.range_eq]; exact isCompact_range hΨ⟩
  let H : E ≃ₜ HXP3T95HT.R (cx F) := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) f.continuous
  exact ⟨H⟩

theorem arcs_gen {E J V : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E] [Fintype J] [DecidableEq J] [Nonempty J] [LinearOrder V] (γ : J → C(I, E)) (hsurj : ∀ x, ∃ j t, γ j t = x)
    (hinj : ∀ j j' t t', γ j t = γ j' t' → (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)))
    (hpair : ∀ j j', ({γ j 0, γ j 1} : Set E) = {γ j' 0, γ j' 1} → j = j')
    (nm : V → E) (hnm : Function.Injective nm) (a b : J → V) (ha : ∀ j, nm (a j) = γ j 0) (hb : ∀ j, nm (b j) = γ j 1) (hab : ∀ j, a j ≠ b j) :
    ∃ β : ℕ, Nonempty (ContinuousMap.HomotopyEquiv E (P3T95H.SphereWedge (1 : ℤ) β)) := by
  let F : J → Finset V := fun j => {a j, b j}
  have h2 : ∀ j, (F j).card = 2 := fun j => Finset.card_pair (hab j)
  have hFi : Function.Injective F := fun j j' h => hpair j j' (by
    have h3 := congrArg (fun s : Finset V => nm '' (s : Set V)) h
    simpa [F, image_pair, ha, hb] using h3)
  have hc := arcs_named γ hsurj hinj nm hnm a b ha hb F fun _ => rfl
  obtain ⟨β, ⟨e⟩⟩ := shell_wedge F h2 hFi hc
  obtain ⟨H⟩ := arcs_real γ hsurj hinj nm hnm a b ha hb hab F (fun _ => rfl) hFi
  exact ⟨β, ⟨(H.trans (HXP3T95HT.realHomeo (cx_complex F)).symm).toHomotopyEquiv.trans e⟩⟩

/-- **Arcs** -/
theorem arcs_bouquet {E J : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E] [Fintype J] [Nonempty J] (γ : J → C(I, E)) (hsurj : ∀ x, ∃ j t, γ j t = x)
    (hinj : ∀ j j' t t', γ j t = γ j' t' → (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)))
    (hends : ∀ j, γ j 0 ≠ γ j 1)
    (hpair : ∀ j j', ({γ j 0, γ j 1} : Set E) = {γ j' 0, γ j' 1} → j = j') :
    ∃ β : ℕ, Nonempty (ContinuousMap.HomotopyEquiv E (P3T95H.SphereWedge (1 : ℤ) β)) := by
  classical
  let Vs : Set E := (range fun j => γ j 0) ∪ range fun j => γ j 1
  have hfin : Vs.Finite := (finite_range _).union (finite_range _)
  have : Fintype Vs := hfin.fintype
  let _ : LinearOrder Vs := LinearOrder.lift' (Fintype.equivFin Vs) (Fintype.equivFin Vs).injective
  let a : J → Vs := fun j => ⟨γ j 0, Or.inl ⟨j, rfl⟩⟩
  let b : J → Vs := fun j => ⟨γ j 1, Or.inr ⟨j, rfl⟩⟩
  have hab : ∀ j, a j ≠ b j := fun j h => hends j (congrArg Subtype.val h)
  exact arcs_gen γ hsurj hinj hpair Subtype.val Subtype.val_injective a b (fun _ => rfl) (fun _ => rfl) hab

end WLevel
end
end
