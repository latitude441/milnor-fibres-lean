/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# Atoms of invariant faces

HAND PROOF. Let `Y` be a complex and `T` a map on its vertices. A finite set `s` with `T(s) = s` is
invariant; then `T` is injective on `s`. A subset of an invariant set that `T` maps into itself is
invariant, and the difference of two nested invariant sets is invariant (`image_sdiff_eq`).

Let `s` be an invariant face and `v ∈ s`. Let `a` be an invariant subset of `s` that contains `v`
and has the least size. Then `a` is an atom: let `t` be a non-empty invariant subset of `a`. If `v ∈
t`, then `t = a` by the choice of `a`. If `v ∉ t`, then `a ∖ t` is a smaller invariant set with `v`,
a contradiction (`exists_atom_of_mem`). Two atoms with a common vertex are equal, because the
intersection is invariant and non-empty (`atom_eq_of_mem`).

So each invariant face is the disjoint union of the atoms in it, and the set of the atoms is
determined by the union. This is the bijection between the faces of `O_T(Y)` and the invariant faces
of `Y` (`orbitC_faces`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

namespace OrbitApi

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {V : Type*} [LinearOrder V]

/-- Membership in `atoms`, unfolded. -/
theorem mem_atoms_iff {Y : Finset (Finset V)} {T : V → V} {s : Finset V} :
    s ∈ atoms Y T ↔ s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧
      ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s := by
  unfold atoms
  rw [Finset.mem_filter]

/-- Membership in `orbitC`, unfolded. -/
theorem mem_orbitC_iff {Y : Finset (Finset V)} {T : V → V} {A : Finset (AtomOf V)} :
    A ∈ orbitC Y T ↔ A ⊆ (atoms Y T).map (AtomOf.emb V) ∧ A.biUnion AtomOf.val ∈ Y := by
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- (L1) INJ: `T` is injective on a finite set it maps onto itself. -/
theorem injOn_of_image_eq {T : V → V} {s : Finset V} (hT : s.image T = s) :
    Set.InjOn T (s : Set V) :=
  Finset.injOn_of_card_image_eq (by rw [hT])

/-- `T` maps an invariant set into itself. -/
theorem mem_of_image_eq {T : V → V} {s : Finset V} (hT : s.image T = s) {x : V} (hx : x ∈ s) :
    T x ∈ s := by
  rw [← hT]
  exact Finset.mem_image_of_mem T hx

/-- A subset `t` of an invariant set `a` that `T` maps into itself is invariant. -/
theorem image_eq_of_subset {T : V → V} {a t : Finset V} (ha : a.image T = a) (hta : t ⊆ a)
    (hmaps : ∀ x ∈ t, T x ∈ t) : t.image T = t := by
  have hinj : Set.InjOn T (t : Set V) := (injOn_of_image_eq ha).mono (Finset.coe_subset.2 hta)
  exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps)
    (by rw [Finset.card_image_of_injOn hinj])

/-- (L2) INV-SDIFF: the difference of two nested invariant sets is invariant. -/
theorem image_sdiff_eq {T : V → V} {a t : Finset V} (ha : a.image T = a) (hta : t ⊆ a)
    (ht : t.image T = t) : (a \ t).image T = a \ t := by
  apply image_eq_of_subset ha Finset.sdiff_subset
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨mem_of_image_eq ha hx.1, fun hTx => hx.2 ?_⟩
  rw [← ht] at hTx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hTx
  have hyx' : y = x :=
    injOn_of_image_eq ha (Finset.mem_coe.2 (hta hy)) (Finset.mem_coe.2 hx.1) hyx
  rw [← hyx']
  exact hy

theorem exists_atom_of_mem {Y : Finset (Finset V)} {T : V → V} (hY : IsComplex Y) {s : Finset V}
    (hs : s ∈ Y) (hT : s.image T = s) {v : V} (hv : v ∈ s) :
    ∃ a ∈ atoms Y T, a ⊆ s ∧ v ∈ a := by
  obtain ⟨a, haC, hmin⟩ := Finset.exists_min_image
    (Y.filter fun t => t ⊆ s ∧ v ∈ t ∧ t.image T = t) Finset.card
    ⟨s, Finset.mem_filter.2 ⟨hs, Finset.Subset.refl s, hv, hT⟩⟩
  obtain ⟨haY, has, hva, haT⟩ := Finset.mem_filter.1 haC
  refine ⟨a, mem_atoms_iff.2 ⟨haY, ⟨v, hva⟩, haT, ?_⟩, has, hva⟩
  intro t htY hta htne htT
  by_cases hvt : v ∈ t
  · exact Finset.eq_of_subset_of_card_le hta
      (hmin t (Finset.mem_filter.2 ⟨htY, hta.trans has, hvt, htT⟩))
  · exfalso
    have hdY : a \ t ∈ Y := hY.2 a haY (a \ t) Finset.sdiff_subset
    have hdT : (a \ t).image T = a \ t := image_sdiff_eq haT hta htT
    have hvd : v ∈ a \ t := Finset.mem_sdiff.2 ⟨hva, hvt⟩
    have h1 : a.card ≤ (a \ t).card :=
      hmin (a \ t) (Finset.mem_filter.2 ⟨hdY, Finset.sdiff_subset.trans has, hvd, hdT⟩)
    have h2 : (a \ t).card < a.card := Finset.card_lt_card (Finset.sdiff_ssubset hta htne)
    omega

/-- (L4) DISJOINT: two atoms with a common vertex are equal. -/
theorem atom_eq_of_mem {Y : Finset (Finset V)} {T : V → V} (hY : IsComplex Y) {a b : Finset V}
    (ha : a ∈ atoms Y T) (hb : b ∈ atoms Y T) {v : V} (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
  obtain ⟨haY, -, haT, hamin⟩ := mem_atoms_iff.1 ha
  obtain ⟨-, -, hbT, hbmin⟩ := mem_atoms_iff.1 hb
  have hiY : a ∩ b ∈ Y := hY.2 a haY (a ∩ b) Finset.inter_subset_left
  have hiT : (a ∩ b).image T = a ∩ b := by
    apply image_eq_of_subset haT Finset.inter_subset_left
    intro x hx
    rw [Finset.mem_inter] at hx ⊢
    exact ⟨mem_of_image_eq haT hx.1, mem_of_image_eq hbT hx.2⟩
  have hne : (a ∩ b).Nonempty := ⟨v, Finset.mem_inter.2 ⟨hva, hvb⟩⟩
  have h1 : a ∩ b = a := hamin (a ∩ b) hiY Finset.inter_subset_left hne hiT
  have h2 : a ∩ b = b := hbmin (a ∩ b) hiY Finset.inter_subset_right hne hiT
  exact h1.symm.trans h2

/-- The union of the image of a family of sets under `AtomOf.emb` is the union of the family. -/
theorem biUnion_map_emb (S : Finset (Finset V)) :
    (S.map (AtomOf.emb V)).biUnion AtomOf.val = S.biUnion id := by
  ext v
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨AtomOf.emb V a, Finset.mem_map_of_mem _ ha, hv⟩

end Internal

section Exports

variable {V : Type*} [LinearOrder V]

theorem orbitC_isComplex (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) :
    IsComplex (orbitC Y T) := by
  refine ⟨?_, ?_⟩
  · rw [mem_orbitC_iff]
    refine ⟨Finset.empty_subset _, ?_⟩
    rw [Finset.biUnion_empty]
    exact hY.1
  · intro A hA B hBA
    rw [mem_orbitC_iff] at hA ⊢
    exact ⟨hBA.trans hA.1, hY.2 _ hA.2 _ (Finset.biUnion_subset_biUnion_of_subset_left _ hBA)⟩

theorem biUnion_atoms_of_invariant (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset V)
    (hs : s ∈ Y) (hT : s.image T = s) :
    ((atoms Y T).filter fun a => a ⊆ s).biUnion id = s := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_filter.1 ha).2 hva
  · intro v hv
    obtain ⟨a, ha, has, hva⟩ := exists_atom_of_mem hY hs hT hv
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, has⟩, hva⟩

theorem orbitC_faces (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) :
    (orbitC Y T).image (fun A => A.biUnion AtomOf.val) = Y.filter (fun s => s.image T = s) ∧
      Set.InjOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) ↑(orbitC Y T) := by
  refine ⟨?_, ?_⟩
  · ext s
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [mem_orbitC_iff] at hA
      refine ⟨hA.2, ?_⟩
      rw [Finset.biUnion_image]
      apply Finset.biUnion_congr rfl
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hA.1 hx)
      exact (mem_atoms_iff.1 ha).2.2.1
    · rintro ⟨hs, hT⟩
      have hU : (((atoms Y T).filter fun a => a ⊆ s).map (AtomOf.emb V)).biUnion AtomOf.val = s := by
        rw [biUnion_map_emb]
        exact biUnion_atoms_of_invariant Y T hY s hs hT
      refine ⟨((atoms Y T).filter fun a => a ⊆ s).map (AtomOf.emb V), ?_, hU⟩
      rw [mem_orbitC_iff, hU]
      exact ⟨Finset.map_subset_map.2 (Finset.filter_subset _ _), hs⟩
  · have key : ∀ A A' : Finset (AtomOf V), A ⊆ (atoms Y T).map (AtomOf.emb V) →
        A' ⊆ (atoms Y T).map (AtomOf.emb V) → A.biUnion AtomOf.val = A'.biUnion AtomOf.val →
          A ⊆ A' := by
      intro A A' hA hA' h x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hA hx)
      obtain ⟨v, hv⟩ := (mem_atoms_iff.1 ha).2.1
      have hv' : v ∈ A'.biUnion AtomOf.val := by
        rw [← h]
        exact Finset.mem_biUnion.2 ⟨AtomOf.emb V a, hx, hv⟩
      obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.1 hv'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (hA' hy)
      have hab : a = b := atom_eq_of_mem hY ha hb hv hvy
      rw [hab]
      exact hy
    intro A hA A' hA' hAA'
    rw [Finset.mem_coe, mem_orbitC_iff] at hA hA'
    exact Finset.Subset.antisymm (key A A' hA.1 hA'.1 hAA') (key A' A hA'.1 hA.1 hAA'.symm)

theorem verts_orbitC (Y : Finset (Finset V)) (T : V → V) :
    verts (orbitC Y T) = (atoms Y T).map (AtomOf.emb V) := by
  ext x
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, hx⟩
    rw [mem_orbitC_iff] at hx
    exact hx.1 (Finset.mem_singleton_self x)
  · intro hx
    have hsing : ({x} : Finset (AtomOf V)) ∈ orbitC Y T := by
      rw [mem_orbitC_iff]
      refine ⟨Finset.singleton_subset_iff.2 hx, ?_⟩
      rw [Finset.singleton_biUnion]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      exact (mem_atoms_iff.1 ha).1
    exact ⟨⟨{x}, hsing, Finset.mem_singleton_self x⟩, hsing⟩

end Exports

end OrbitApi

end F16
