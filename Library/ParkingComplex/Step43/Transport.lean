/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main

@[expose] public section

/-!
# A bijection that commutes with `T` maps atoms to atoms

HAND PROOF. Let `Ψ` be a bijection from the vertices of `Y` to those of `Y'` that respects the faces
and satisfies `Ψ T = T' Ψ`. For a set `s` of vertices `T'(Ψ(s)) = Ψ(T(s))`. As `Ψ` is injective,
`Ψ(s)` is invariant under `T'` exactly when `s` is invariant under `T`. The subsets of `Ψ(a)` are
the images of the subsets of `a`, so `Ψ(a)` is an atom exactly when `a` is one
(`vm_image_mem_atoms_iff`). Each atom of `Y'` is the image of its inverse image, which is an atom
(`vm_exists_atom_preimage`).

So `a ↦ Ψ(a)` is a bijection of the atoms. The union of the images is the image of the union, so it
respects the faces of the complexes of the atoms, and it keeps the number of the vertices of an atom
(`vmap_orbitC`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F43

namespace Transport

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- (a) A map injective on `X` is injective on the subsets of `X` (as a map of finite sets). -/
theorem vm_image_inj {V V' : Type*} [LinearOrder V] [LinearOrder V'] {X : Finset V} {Ψ : V → V'}
    (hI : Set.InjOn Ψ ↑X) {a b : Finset V} (ha : a ⊆ X) (hb : b ⊆ X) (h : a.image Ψ = b.image Ψ) :
    a = b := by
  have key : ∀ c d : Finset V, c ⊆ X → d ⊆ X → c.image Ψ = d.image Ψ → c ⊆ d := by
    intro c d hc hd hcd v hv
    have hv' : Ψ v ∈ d.image Ψ := by
      rw [← hcd]
      exact Finset.mem_image_of_mem Ψ hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv'
    have hwv' : w = v := hI (Finset.mem_coe.2 (hd hw)) (Finset.mem_coe.2 (hc hv)) hwv
    rw [← hwv']
    exact hw
  exact Finset.Subset.antisymm (key a b ha hb h) (key b a hb ha h.symm)

/-- (b) `T'(Ψ(s)) = Ψ(T(s))` for `s ⊆ X` when `Ψ ∘ T = T' ∘ Ψ` on `X`. -/
theorem vm_image_comm {V V' : Type*} [LinearOrder V] [LinearOrder V'] {X : Finset V} {T : V → V}
    {T' : V' → V'} {Ψ : V → V'} (hT : ∀ v ∈ X, Ψ (T v) = T' (Ψ v)) {s : Finset V} (hs : s ⊆ X) :
    (s.image Ψ).image T' = (s.image T).image Ψ := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro v hv
  exact (hT v (hs (Finset.mem_coe.1 hv))).symm

/-- (b) `Ψ(s)` is `T'`-invariant iff `s` is `T`-invariant, for `s ⊆ X`, `Ψ` injective on `X`, `T` mapping `X`
into itself (`hTm`, used for `T(s) ⊆ X` in the converse) and `Ψ ∘ T = T' ∘ Ψ` on `X`. -/
theorem vm_image_invariant_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {X : Finset V}
    {T : V → V} {T' : V' → V'} {Ψ : V → V'} (hI : Set.InjOn Ψ ↑X) (hTm : Set.MapsTo T ↑X ↑X)
    (hT : ∀ v ∈ X, Ψ (T v) = T' (Ψ v)) {s : Finset V} (hs : s ⊆ X) :
    (s.image Ψ).image T' = s.image Ψ ↔ s.image T = s := by
  rw [vm_image_comm hT hs]
  constructor
  · intro h
    have hTs : s.image T ⊆ X := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_coe.1 (hTm (Finset.mem_coe.2 (hs hv)))
    exact vm_image_inj hI hTs hs h
  · intro h
    rw [h]

/-- (c) Atoms correspond along `Ψ`: for a set `a` of vertices of `Y`, `Ψ(a)` is an atom of `(Y', T')` iff `a` is
an atom of `(Y, T)`. -/
theorem vm_image_mem_atoms_iff {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (Y' : Finset (Finset V')) (T : V → V) (T' : V' → V') (Ψ : V → V')
    (hI : Set.InjOn Ψ ↑(verts Y)) (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v)) {a : Finset V} (ha : a ⊆ verts Y) :
    a.image Ψ ∈ atoms Y' T' ↔ a ∈ atoms Y T := by
  rw [F16.OrbitApi.mem_atoms_iff, F16.OrbitApi.mem_atoms_iff, ← hface a ha, Finset.image_nonempty,
    vm_image_invariant_iff hI hTm hT ha]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t ht hta htne htT => ?_⟩
    have hts : t ⊆ verts Y := hta.trans ha
    exact vm_image_inj hI hts ha (h4 (t.image Ψ) ((hface t hts).1 ht)
      (Finset.image_subset_image hta) (htne.image Ψ) ((vm_image_invariant_iff hI hTm hT hts).2 htT))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t' ht' hta' htne' htT' => ?_⟩
    have hpre : (a.filter (fun v => Ψ v ∈ t')).image Ψ = t' := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.1 hv).2
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hta' hx)
        exact ⟨v, Finset.mem_filter.2 ⟨hv, hx⟩, rfl⟩
    obtain ⟨t, hta, rfl⟩ : ∃ t : Finset V, t ⊆ a ∧ t.image Ψ = t' :=
      ⟨a.filter (fun v => Ψ v ∈ t'), Finset.filter_subset _ _, hpre⟩
    have hts : t ⊆ verts Y := hta.trans ha
    rw [h4 t ((hface t hts).2 ht') hta (Finset.image_nonempty.1 htne')
      ((vm_image_invariant_iff hI hTm hT hts).1 htT')]

/-- (d) Every atom of `(Y', T')` is the image of an atom of `(Y, T)`: an atom of `Y'` is a set of vertices of `Y'`
(`hY'`), so it is the image of its preimage in `verts Y` (`Ψ` maps `verts Y` onto `verts Y'`), an atom by (c). -/
theorem vm_exists_atom_preimage {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (Y' : Finset (Finset V')) (T : V → V) (T' : V' → V') (Ψ : V → V')
    (hY' : IsComplex Y') (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hbij : Set.BijOn Ψ ↑(verts Y) ↑(verts Y'))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v)) {a' : Finset V'} (ha' : a' ∈ atoms Y' T') :
    ∃ a : Finset V, a ∈ atoms Y T ∧ a.image Ψ = a' := by
  have ha'v : a' ⊆ verts Y' :=
    F18.JoinApi.face_subset_verts Y' hY' a' (F16.atoms_spec Y' T' a' ha').1
  have hai : ((verts Y).filter (fun v => Ψ v ∈ a')).image Ψ = a' := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 hv).2
    · intro hx
      obtain ⟨v, hv, hvx⟩ := hbij.surjOn (Finset.mem_coe.2 (ha'v hx))
      refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hv, ?_⟩, hvx⟩
      rw [hvx]
      exact hx
  refine ⟨(verts Y).filter (fun v => Ψ v ∈ a'), ?_, hai⟩
  have hsub : (verts Y).filter (fun v => Ψ v ∈ a') ⊆ verts Y := Finset.filter_subset _ _
  have key := vm_image_mem_atoms_iff Y Y' T T' Ψ hbij.injOn hTm hface hT hsub
  rw [hai] at key
  exact key.1 ha'

end Internal

section Exports

variable {V : Type*} [LinearOrder V]

theorem vmap_orbitC {V' : Type*} [LinearOrder V'] (Y : Finset (Finset V)) (Y' : Finset (Finset V'))
    (T : V → V) (T' : V' → V') (Ψ : V → V') (hY : IsComplex Y) (hY' : IsComplex Y')
    (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hbij : Set.BijOn Ψ ↑(verts Y) ↑(verts Y'))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v)) :
    Set.BijOn (Shared.amap Ψ) ↑(verts (orbitC Y T)) ↑(verts (orbitC Y' T')) ∧
      (∀ S ⊆ verts (orbitC Y T), S ∈ orbitC Y T ↔ S.image (Shared.amap Ψ) ∈ orbitC Y' T') ∧
        ∀ A ∈ verts (orbitC Y T), (Shared.amap Ψ A).val.card = A.val.card := by
  have hI : Set.InjOn Ψ ↑(verts Y) := hbij.injOn
  have hAv : ∀ A ∈ verts (orbitC Y T), A.val ⊆ verts Y := fun A hA =>
    F18.JoinApi.face_subset_verts Y hY A.val
      (F16.atoms_spec Y T A.val ((F18.JoinApi.mem_verts_orbitC_iff Y T A).1 hA)).1
  have hmaps : ∀ A ∈ verts (orbitC Y T), Shared.amap Ψ A ∈ verts (orbitC Y' T') := by
    intro A hA
    rw [F18.JoinApi.mem_verts_orbitC_iff, Shared.amap_val]
    exact (vm_image_mem_atoms_iff Y Y' T T' Ψ hI hTm hface hT (hAv A hA)).2
      ((F18.JoinApi.mem_verts_orbitC_iff Y T A).1 hA)
  refine ⟨Set.BijOn.mk ?_ ?_ ?_, ?_, ?_⟩
  ·
    intro A hA
    exact Finset.mem_coe.2 (hmaps A (Finset.mem_coe.1 hA))
  ·
    intro A hA B hB h
    rw [Shared.atomOf_eq_iff]
    have h' : (Shared.amap Ψ A).val = (Shared.amap Ψ B).val := by rw [h]
    rw [Shared.amap_val, Shared.amap_val] at h'
    exact vm_image_inj hI (hAv A (Finset.mem_coe.1 hA)) (hAv B (Finset.mem_coe.1 hB)) h'
  ·
    intro B hB
    have hB' : B.val ∈ atoms Y' T' :=
      (F18.JoinApi.mem_verts_orbitC_iff Y' T' B).1 (Finset.mem_coe.1 hB)
    obtain ⟨a, ha, hab⟩ := vm_exists_atom_preimage Y Y' T T' Ψ hY' hTm hbij hface hT hB'
    rw [Set.mem_image]
    refine ⟨AtomOf.mk a, Finset.mem_coe.2 ((F18.JoinApi.mem_verts_orbitC_iff Y T _).2 ha), ?_⟩
    rw [Shared.atomOf_eq_iff, Shared.amap_val]
    exact hab
  ·
    intro S hS
    have hS' : S ⊆ (atoms Y T).map (AtomOf.emb V) := by
      intro A hA
      have hA' := hS hA
      rw [F16.OrbitApi.verts_orbitC] at hA'
      exact hA'
    have hSY : S.biUnion AtomOf.val ⊆ verts Y := by
      intro v hv
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hv
      exact hAv A (hS hA) hvA
    have hSi : S.image (Shared.amap Ψ) ⊆ (atoms Y' T').map (AtomOf.emb V') := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      have hB' := hmaps A (hS hA)
      rw [F16.OrbitApi.verts_orbitC] at hB'
      exact hB'
    have hU : (S.image (Shared.amap Ψ)).biUnion AtomOf.val = (S.biUnion AtomOf.val).image Ψ := by
      ext x
      rw [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨B, hB, hxB⟩
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
        rw [Shared.amap_val] at hxB
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hxB
        exact ⟨v, Finset.mem_biUnion.2 ⟨A, hA, hv⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hv
        refine ⟨Shared.amap Ψ A, Finset.mem_image_of_mem _ hA, ?_⟩
        rw [Shared.amap_val]
        exact Finset.mem_image_of_mem Ψ hvA
    rw [F16.OrbitApi.mem_orbitC_iff, F16.OrbitApi.mem_orbitC_iff, hU, ← hface _ hSY]
    exact ⟨fun h => ⟨hSi, h.2⟩, fun h => ⟨hS', h.2⟩⟩
  ·
    intro A hA
    rw [Shared.amap_val]
    exact Finset.card_image_of_injOn (hI.mono (Finset.coe_subset.2 (hAv A hA)))

end Exports

end Transport

end F43
