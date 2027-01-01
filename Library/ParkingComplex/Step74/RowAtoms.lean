/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.RowFaces

@[expose] public section

/-!
# The orbits of the doubled complex inside one copy

HAND PROOF. The doubled complex has two copies of the vertices of the parking complex. The theorem `atoms_xi_half` says that the vertices of the orbit
complex of `T_w` that lie in one copy are the vertices of the orbit complex of the parking complex for `S w` (first copy) or `S R w` (second copy). A
set inside one copy is the image of a set of vertices of the parking complex (`eq_image_vtx`), and it is a face exactly when that set is a face
(`xi_half_faces`). On this copy `T_w` is the map `S w` or `S R w` (`image_pi_half`). The vertices of an orbit complex are the smallest nonempty
invariant faces, so both conditions pass through the injective map in both directions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.RowAtoms

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Helpers

variable {B : Type}

theorem mk_vtx {b : Bool} {v : XiVtx B} (h : v.half = b) : XiVtx.mk b v.vtx = v := by
  cases v
  subst h
  rfl

theorem eq_image_vtx {b : Bool} {S : Finset (XiVtx B)} (hS : ∀ v ∈ S, v.half = b) :
    S = (S.image XiVtx.vtx).image (XiVtx.mk b) := by
  ext v
  rw [Finset.image_image, Finset.mem_image]
  constructor
  · intro hv
    exact ⟨v, hv, mk_vtx (hS v hv)⟩
  · rintro ⟨v', hv', hvv'⟩
    rw [← hvv']
    show XiVtx.mk b v'.vtx ∈ S
    rw [mk_vtx (hS v' hv')]
    exact hv'

theorem half_of_mem_image {b : Bool} {t : Finset (CPFVtx B)} {v : XiVtx B} (hv : v ∈ t.image (XiVtx.mk b)) :
    v.half = b := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
  rfl

end Helpers

section RowAtoms

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

omit [DecidableEq B] in
theorem image_pi_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) (b : Bool)
    {t : Finset (CPFVtx B)} (ht : t.image (XiVtx.mk b) ∈ Xi cs χ ω k) :
    (t.image (XiVtx.mk b)).image π =
      (t.image (Tmap χ (if b then Refl.SR else Refl.S) w)).image (XiVtx.mk b) := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  show π (XiVtx.mk b x) = XiVtx.mk b (Tmap χ (if b then Refl.SR else Refl.S) w x)
  exact (hπ _ ht (XiVtx.mk b x) (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))).trans rfl

theorem atoms_xi_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) (b : Bool) :
    (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) =
      (atoms (cpf cs χ) (Tmap χ (if b then Refl.SR else Refl.S) w)).image (fun s => s.image (XiVtx.mk b)) := by
  have hinj : Function.Injective (Finset.image (XiVtx.mk (B := B) b)) :=
    Finset.image_injective (F74.RowFaces.mk_injective b)
  have hface : ∀ t : Finset (CPFVtx B), t.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ t ∈ cpf cs χ :=
    F74.RowFaces.xi_half_faces cs χ ω k hU1 b
  have hinv : ∀ t : Finset (CPFVtx B), t.image (XiVtx.mk b) ∈ Xi cs χ ω k →
      ((t.image (XiVtx.mk b)).image π = t.image (XiVtx.mk b) ↔
        t.image (Tmap χ (if b then Refl.SR else Refl.S) w) = t) := by
    intro t ht
    rw [image_pi_half cs χ ω k w π hπ b ht]
    exact hinj.eq_iff
  ext S
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  ·
    rintro ⟨hSa, hSb⟩
    obtain ⟨hSX, hSne, hSπ, hSmin⟩ := OrbitApi.mem_atoms_iff.1 hSa
    have hSt : S = (S.image XiVtx.vtx).image (XiVtx.mk b) := eq_image_vtx hSb
    have htX : (S.image XiVtx.vtx).image (XiVtx.mk b) ∈ Xi cs χ ω k := by
      rw [← hSt]
      exact hSX
    refine ⟨S.image XiVtx.vtx, ?_, hSt.symm⟩
    rw [OrbitApi.mem_atoms_iff]
    refine ⟨(hface _).1 htX, hSne.image _, ?_, ?_⟩
    · rw [← hinv _ htX, ← hSt]
      exact hSπ
    · intro t' ht'c ht't ht'ne ht'T
      have h1 : t'.image (XiVtx.mk b) ∈ Xi cs χ ω k := (hface t').2 ht'c
      have h2 : t'.image (XiVtx.mk b) ⊆ S := by
        rw [hSt]
        exact Finset.image_subset_image ht't
      have h4 : (t'.image (XiVtx.mk b)).image π = t'.image (XiVtx.mk b) := (hinv t' h1).2 ht'T
      have h5 : t'.image (XiVtx.mk b) = S := hSmin _ h1 h2 (ht'ne.image _) h4
      apply hinj
      exact h5.trans hSt
  ·
    rintro ⟨t, hta, rfl⟩
    obtain ⟨htc, htne, htT, htmin⟩ := OrbitApi.mem_atoms_iff.1 hta
    have h1 : t.image (XiVtx.mk b) ∈ Xi cs χ ω k := (hface t).2 htc
    refine ⟨?_, fun v hv => half_of_mem_image hv⟩
    rw [OrbitApi.mem_atoms_iff]
    refine ⟨h1, htne.image _, (hinv t h1).2 htT, ?_⟩
    intro S' hS'X hS't hS'ne hS'π
    have hS'b : ∀ v ∈ S', v.half = b := fun v hv => half_of_mem_image (hS't hv)
    have hS't' : S' = (S'.image XiVtx.vtx).image (XiVtx.mk b) := eq_image_vtx hS'b
    have h1' : (S'.image XiVtx.vtx).image (XiVtx.mk b) ∈ Xi cs χ ω k := by
      rw [← hS't']
      exact hS'X
    have ht'c : S'.image XiVtx.vtx ∈ cpf cs χ := (hface _).1 h1'
    have ht't : S'.image XiVtx.vtx ⊆ t := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hS't hv)
      exact hy
    have ht'T : (S'.image XiVtx.vtx).image (Tmap χ (if b then Refl.SR else Refl.S) w) = S'.image XiVtx.vtx := by
      rw [← hinv _ h1', ← hS't']
      exact hS'π
    have := htmin _ ht'c ht't (hS'ne.image _) ht'T
    rw [hS't', this]

end RowAtoms

end F74.RowAtoms
