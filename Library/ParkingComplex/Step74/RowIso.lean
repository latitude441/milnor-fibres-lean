/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.RowAtoms
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# The two halves of the orbit complex of the doubled complex

HAND PROOF. The theorem `traceIsRowAt` says that the orbit complex of `T_w` on the doubled complex, restricted to the orbits in one copy, is
isomorphic to the orbit complex of the parking complex for `S w` (first copy) or `S R w` (second copy). The embedding of the copy sends an orbit to
its image. By `atoms_xi_half` it gives a bijection between the vertices of the two orbit complexes (`mem_halfAtoms_iff`). A set of orbits is a face
when the union of its orbits is a face. The union passes through the embedding (`biUnion_map_atomEmb`), and `xi_half_faces` says that the image is a
face exactly when the set is one. So the restricted complex is the image of the orbit complex under an injective map (`induced_half_eq`), and such an
image is isomorphic to the complex.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.RowIso

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Helpers

variable {B : Type}

noncomputable def atomEmb (b : Bool) : AtomOf (CPFVtx B) ↪ AtomOf (XiVtx B) :=
  ⟨fun A => ⟨A.val.image (XiVtx.mk b)⟩, fun A A' h => by
    cases A
    cases A'
    congr 1
    exact Finset.image_injective (F74.RowFaces.mk_injective b) (congrArg AtomOf.val h)⟩

theorem biUnion_map_atomEmb (b : Bool) (A : Finset (AtomOf (CPFVtx B))) :
    (A.map (atomEmb b)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image (XiVtx.mk b) := by
  ext v
  rw [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hvx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hvx
    exact ⟨y, Finset.mem_biUnion.2 ⟨a, ha, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
    exact ⟨atomEmb b a, Finset.mem_map_of_mem _ ha, Finset.mem_image_of_mem (XiVtx.mk b) hya⟩

end Helpers

section RowIso

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem mem_halfAtoms_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) (b : Bool)
    (x : AtomOf (XiVtx B)) :
    x ∈ halfAtoms (orbitC (Xi cs χ ω k) π) b ↔
      ∃ t ∈ atoms (cpf cs χ) (Tmap χ (if b then Refl.SR else Refl.S) w), atomEmb b ⟨t⟩ = x := by
  have hA := F74.RowAtoms.atoms_xi_half cs χ ω k hU1 w π hπ b
  unfold halfAtoms
  rw [Finset.mem_filter, verts_orbitC, Finset.mem_map]
  constructor
  · rintro ⟨⟨S, hS, hSx⟩, hb⟩
    subst hSx
    have hS' : S ∈ (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) :=
      Finset.mem_filter.2 ⟨hS, hb⟩
    rw [hA, Finset.mem_image] at hS'
    obtain ⟨t, ht, htS⟩ := hS'
    exact ⟨t, ht, congrArg (AtomOf.emb (XiVtx B)) htS⟩
  · rintro ⟨t, ht, htx⟩
    subst htx
    have hS' : t.image (XiVtx.mk b) ∈ (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) := by
      rw [hA]
      exact Finset.mem_image_of_mem _ ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS'
    exact ⟨⟨_, h1, rfl⟩, h2⟩

theorem induced_half_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) (b : Bool) :
    induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) b) =
      (Kfw cs χ (if b then Refl.SR else Refl.S) w).image (Finset.map (atomEmb b)) := by
  have hH := mem_halfAtoms_iff cs χ ω k hU1 w π hπ b
  have hface := F74.RowFaces.xi_half_faces cs χ ω k hU1 b
  have hHsub : halfAtoms (orbitC (Xi cs χ ω k) π) b ⊆ (atoms (Xi cs χ ω k) π).map (AtomOf.emb (XiVtx B)) := by
    rw [← verts_orbitC]
    exact Finset.filter_subset _ _
  ext A
  unfold induced
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  ·
    rintro ⟨hAΦ, hAH⟩
    have hA'A : (((atoms (cpf cs χ) (Tmap χ (if b then Refl.SR else Refl.S) w)).map
        (AtomOf.emb (CPFVtx B))).filter (fun a => atomEmb b a ∈ A)).map (atomEmb b) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := (hH x).1 (hAH hx)
        exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
    refine ⟨_, ?_, hA'A⟩
    show _ ∈ orbitC (cpf cs χ) (Tmap χ (if b then Refl.SR else Refl.S) w)
    rw [OrbitApi.mem_orbitC_iff]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← hface, ← biUnion_map_atomEmb, hA'A]
    exact (OrbitApi.mem_orbitC_iff.1 hAΦ).2
  ·
    rintro ⟨A', hA'K, rfl⟩
    have hA'O : A' ∈ orbitC (cpf cs χ) (Tmap χ (if b then Refl.SR else Refl.S) w) := hA'K
    obtain ⟨hA'sub, hA'cpf⟩ := OrbitApi.mem_orbitC_iff.1 hA'O
    have hsubH : A'.map (atomEmb b) ⊆ halfAtoms (orbitC (Xi cs χ ω k) π) b := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (hA'sub ha)
      exact (hH _).2 ⟨t, ht, rfl⟩
    refine ⟨?_, hsubH⟩
    rw [OrbitApi.mem_orbitC_iff]
    refine ⟨hsubH.trans hHsub, ?_⟩
    rw [biUnion_map_atomEmb, hface]
    exact hA'cpf

theorem simpIso_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) (b : Bool) :
    SimpIso (induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) b))
      (Kfw cs χ (if b then Refl.SR else Refl.S) w) := by
  rw [induced_half_eq cs χ ω k hU1 w π hπ b]
  have h := (Glue.simpIso_iff_F11 _ _).2
    (F11.Iso.simpIso_image (atomEmb b) (Kfw cs χ (if b then Refl.SR else Refl.S) w)
      (Kfw_isComplex cs χ (if b then Refl.SR else Refl.S) w))
  exact Glue.simpIso_symm _ _ h

theorem traceIsRowAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    TraceIsRowAt cs χ ω k w π := by
  exact ⟨simpIso_half cs χ ω k hU1 w π hπ false, simpIso_half cs χ ω k hU1 w π hπ true⟩

end RowIso

end F74.RowIso
