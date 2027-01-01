/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.SphPerm
public import Library.ParkingComplex.Step74.Fan
public import Library.ParkingComplex.Step74.RowIso
public import Library.MilnorBase.RootSystem.FormABridge

@[expose] public section

/-!
# Restriction to a set of vertices, and an isomorphism

HAND PROOF. Let `Φ` be a complex on a set of vertices. It can be written also on the type of those vertices that occur in it (`res Φ`). The theorem
says that the subcomplex on a set `A` of vertices is the same, up to isomorphism, in both forms. Each face consists of vertices that occur, so the
inclusion of the smaller vertex type into the larger one gives a bijection of faces, and the image of a complex under an injective map is isomorphic
to it.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.Sph

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Transport

variable {V : Type} [LinearOrder V]

theorem simpIso_induced_res (Φ : Finset (Finset V)) (hΦ : IsComplex Φ) (hres : IsComplex (F11.Iso.res Φ))
    (A : Finset {x // x ∈ F11.verts Φ}) (A' : Finset V)
    (hA : ∀ x : {x // x ∈ F11.verts Φ}, x ∈ A ↔ x.1 ∈ A') :
    SimpIso (induced (F11.Iso.res Φ) A) (induced Φ A') := by
  have hsub : ∀ s ∈ Φ, s ⊆ F11.verts Φ := F11.Iso.subset_verts_of_isComplex Φ hΦ
  have hX : IsComplex (induced (F11.Iso.res Φ) A) := by
    refine ⟨(F10.Stellar.mem_induced_iff _ _ _).2 ⟨hres.1, Finset.empty_subset _⟩, fun s hs t hts => ?_⟩
    obtain ⟨hs1, hs2⟩ := (F10.Stellar.mem_induced_iff _ _ _).1 hs
    exact (F10.Stellar.mem_induced_iff _ _ _).2 ⟨hres.2 s hs1 t hts, hts.trans hs2⟩
  have himg : (induced (F11.Iso.res Φ) A).image
      (Finset.map (Function.Embedding.subtype (fun x => x ∈ F11.verts Φ))) = induced Φ A' := by
    ext t
    rw [Finset.mem_image, F10.Stellar.mem_induced_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs1, hs2⟩ := (F10.Stellar.mem_induced_iff _ _ _).1 hs
      refine ⟨(F11.Iso.mem_res Φ hsub s).1 hs1, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact (hA y).1 (hs2 hy)
    · rintro ⟨ht1, ht2⟩
      refine ⟨t.subtype (fun x => x ∈ F11.verts Φ), (F10.Stellar.mem_induced_iff _ _ _).2 ⟨?_, ?_⟩,
        F11.Iso.map_subtype_of_subset (hsub t ht1)⟩
      · rw [F11.Iso.mem_res Φ hsub, F11.Iso.map_subtype_of_subset (hsub t ht1)]
        exact ht1
      · intro y hy
        exact (hA y).2 (ht2 (Finset.mem_subtype.1 hy))
  have h := F11.Iso.simpIso_image (Function.Embedding.subtype (fun x => x ∈ F11.verts Φ)) _ hX
  rw [himg] at h
  exact (F16.Glue.simpIso_iff_F11 _ _).2 h

end Transport

end F74.Sph
