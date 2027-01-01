/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main

@[expose] public section

/-!
# The link of a face in the complex of the atoms

HAND PROOF. Let `O_T(Y)` be the complex whose vertices are the atoms of `(Y, T)` and whose faces are
the sets of atoms with the union in `Y`. Let `s` be a face with the union `τ`. Then the link of `s`
in `O_T(Y)` is `O_T(link(Y, τ))`.

First, `b` is an atom of the link of `τ` exactly when it is an atom of `Y`, is disjoint from `τ`,
and `b ∪ τ ∈ Y` (`atoms_link`): the invariant faces in `b` are the same in both complexes. Second,
an atom that is not in `s` is disjoint from `τ`, because different atoms are disjoint
(`disjoint_val_biUnion`). So a set `t` of atoms is disjoint from `s` with `t ∪ s` a face of `O_T(Y)`
exactly when all its members are atoms of the link and their union is a face of the link.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F43

namespace LinkOrbit

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {V : Type*} [LinearOrder V]

/-- (1) Membership in the embedded atoms, unfolded to the vertex set. -/
theorem mem_map_emb {Y : Finset (Finset V)} {T : V → V} {b : AtomOf V} :
    b ∈ (atoms Y T).map (AtomOf.emb V) ↔ b.val ∈ atoms Y T := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨b.val, h, rfl⟩

theorem atoms_link {Y : Finset (Finset V)} {T : V → V} (hY : IsComplex Y) (τ b : Finset V) :
    b ∈ atoms (link Y τ) T ↔ b ∈ atoms Y T ∧ Disjoint b τ ∧ b ∪ τ ∈ Y := by
  constructor
  · intro hb
    obtain ⟨hbL, hne, hbT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hb
    obtain ⟨hbY, hbd, hbu⟩ := (F1.Sphere.mem_link Y τ b).1 hbL
    refine ⟨F16.OrbitApi.mem_atoms_iff.2 ⟨hbY, hne, hbT, ?_⟩, hbd, hbu⟩
    intro t htY htb htne htT
    have htL : t ∈ link Y τ := by
      refine (F1.Sphere.mem_link Y τ t).2 ⟨htY, Finset.disjoint_of_subset_left htb hbd, ?_⟩
      exact hY.2 _ hbu _ (Finset.union_subset_union htb (Finset.Subset.refl τ))
    exact hmin t htL htb htne htT
  · rintro ⟨hb, hbd, hbu⟩
    obtain ⟨hbY, hne, hbT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hb
    refine F16.OrbitApi.mem_atoms_iff.2 ⟨(F1.Sphere.mem_link Y τ b).2 ⟨hbY, hbd, hbu⟩, hne, hbT, ?_⟩
    intro t htL htb htne htT
    exact hmin t ((F1.Sphere.mem_link Y τ t).1 htL).1 htb htne htT

theorem disjoint_val_biUnion {Y : Finset (Finset V)} {T : V → V} (hY : IsComplex Y) {s : Finset (AtomOf V)}
    (hsA : s ⊆ (atoms Y T).map (AtomOf.emb V)) {b : AtomOf V} (hb : b.val ∈ atoms Y T) (hbs : b ∉ s) :
    Disjoint b.val (s.biUnion AtomOf.val) := by
  rw [Finset.disjoint_biUnion_right]
  intro c hc
  have hbc : b.val ≠ c.val := by
    intro h
    apply hbs
    have hbc' : b = c := F43.Shared.atomOf_eq_iff.2 h
    rw [hbc']
    exact hc
  exact F43.Atom.atoms_disjoint Y T hY hb (mem_map_emb.1 (hsA hc)) hbc

end Internal

section Exports

variable {V : Type*} [LinearOrder V]

theorem link_orbitC (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset (AtomOf V))
    (hs : s ∈ orbitC Y T) : link (orbitC Y T) s = orbitC (link Y (s.biUnion AtomOf.val)) T := by
  obtain ⟨hsA, -⟩ := F16.OrbitApi.mem_orbitC_iff.1 hs
  ext A
  rw [F1.Sphere.mem_link (orbitC Y T) s A]
  constructor
  ·
    rintro ⟨hA, hAs, hAsU⟩
    obtain ⟨hAA, hAY⟩ := F16.OrbitApi.mem_orbitC_iff.1 hA
    have hUY : (A ∪ s).biUnion AtomOf.val ∈ Y := (F16.OrbitApi.mem_orbitC_iff.1 hAsU).2
    have hU : (A ∪ s).biUnion AtomOf.val = A.biUnion AtomOf.val ∪ s.biUnion AtomOf.val :=
      Finset.union_biUnion
    rw [hU] at hUY
    have hdisj : ∀ b ∈ A, Disjoint b.val (s.biUnion AtomOf.val) := fun b hb =>
      disjoint_val_biUnion hY hsA (mem_map_emb.1 (hAA hb)) (Finset.disjoint_left.1 hAs hb)
    have hAd : Disjoint (A.biUnion AtomOf.val) (s.biUnion AtomOf.val) :=
      (Finset.disjoint_biUnion_left A AtomOf.val _).2 hdisj
    refine F16.OrbitApi.mem_orbitC_iff.2 ⟨?_, (F1.Sphere.mem_link Y _ _).2 ⟨hAY, hAd, hUY⟩⟩
    intro b hb
    refine mem_map_emb.2 ((atoms_link hY _ _).2 ⟨mem_map_emb.1 (hAA hb), hdisj b hb, ?_⟩)
    exact hY.2 _ hUY _
      (Finset.union_subset_union (Finset.subset_biUnion_of_mem AtomOf.val hb) (Finset.Subset.refl _))
  ·
    intro hA
    obtain ⟨hAA, hAL⟩ := F16.OrbitApi.mem_orbitC_iff.1 hA
    obtain ⟨hAY, hAd, hAU⟩ := (F1.Sphere.mem_link Y _ _).1 hAL
    have hAA' : A ⊆ (atoms Y T).map (AtomOf.emb V) := fun b hb =>
      mem_map_emb.2 ((atoms_link hY _ _).1 (mem_map_emb.1 (hAA hb))).1
    have hU : (A ∪ s).biUnion AtomOf.val = A.biUnion AtomOf.val ∪ s.biUnion AtomOf.val :=
      Finset.union_biUnion
    refine ⟨F16.OrbitApi.mem_orbitC_iff.2 ⟨hAA', hAY⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro b hbA hbs
      obtain ⟨v, hv⟩ := (F16.atoms_spec Y T b.val (mem_map_emb.1 (hAA' hbA))).2.1
      exact Finset.disjoint_left.1 hAd (Finset.mem_biUnion.2 ⟨b, hbA, hv⟩)
        (Finset.mem_biUnion.2 ⟨b, hbs, hv⟩)
    · refine F16.OrbitApi.mem_orbitC_iff.2 ⟨Finset.union_subset hAA' hsA, ?_⟩
      rw [hU]
      exact hAU

end Exports

end LinkOrbit

end F43
