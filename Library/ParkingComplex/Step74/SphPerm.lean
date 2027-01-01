/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Def

@[expose] public section

/-!
# A permutation of the vertices that extends a symmetry

HAND PROOF. (1) `exists_perm_of_image_eq`: let `Y` be a finite family of finite sets that is closed under subsets, and let `T` be a map with `{T(c) :
c ∈ Y} = Y`. Then a permutation of all vertices agrees with `T` on the vertices of `Y`. The map on faces is a surjection of a finite set onto itself,
so it is injective; single vertices are faces, so `T` is injective on the vertices of `Y` and maps them to such vertices. Extend it by the identity.
(2) The doubled complex is closed under subsets, because it is the family of all subsets of its facets. So for a symmetry `T_w` of the doubled complex
the permutation exists.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.SphPerm

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

/-- HELPER (f74-sph).  A map `T` that carries a finite subset-closed face set `Y` ONTO itself (`c ↦ c.image T`) is
injective on the vertices of `Y` (the face map is a surjection of a finite set onto itself, hence injective, and
singletons are faces) and maps them into themselves; so it extends, by the identity off the vertices of `Y`, to a
permutation of the vertex type. -/
theorem exists_perm_of_image_eq {V : Type} [DecidableEq V] (Y : Finset (Finset V)) (T : V → V)
    (hY : ∀ s ∈ Y, ∀ t, t ⊆ s → t ∈ Y) (hT : Y.image (fun c => c.image T) = Y) :
    ∃ π : V ≃ V, ∀ c ∈ Y, ∀ v ∈ c, π v = T v := by
  have hmaps : ∀ v ∈ Y.biUnion id, T v ∈ Y.biUnion id := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.1 hv
    have hcT : c.image T ∈ Y := by
      have h := Finset.mem_image_of_mem (fun c : Finset V => c.image T) hc
      rwa [hT] at h
    exact Finset.mem_biUnion.2 ⟨c.image T, hcT, Finset.mem_image_of_mem T hvc⟩
  have hinjY : Set.InjOn (fun c : Finset V => c.image T) (Y : Set (Finset V)) :=
    Finset.injOn_of_card_image_eq (by rw [hT])
  have hinj : ∀ u ∈ Y.biUnion id, ∀ v ∈ Y.biUnion id, T u = T v → u = v := by
    intro u hu v hv huv
    obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.1 hv
    have hu1 : ({u} : Finset V) ∈ Y := hY c hc {u} (Finset.singleton_subset_iff.2 huc)
    have hv1 : ({v} : Finset V) ∈ Y := hY d hd {v} (Finset.singleton_subset_iff.2 hvd)
    have h1 : (fun c : Finset V => c.image T) {u} = (fun c : Finset V => c.image T) {v} := by
      simp only [Finset.image_singleton, huv]
    exact Finset.singleton_injective (hinjY (Finset.mem_coe.2 hu1) (Finset.mem_coe.2 hv1) h1)
  let g : (Y.biUnion id) → (Y.biUnion id) := fun x => ⟨T x.1, hmaps x.1 x.2⟩
  have hg : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hinj x.1 x.2 y.1 y.2 (congrArg Subtype.val hxy))
  have hgb : Function.Bijective g := Finite.injective_iff_bijective.1 hg
  refine ⟨Equiv.Perm.ofSubtype (Equiv.ofBijective g hgb), fun c hc v hv => ?_⟩
  have hvS : v ∈ Y.biUnion id := Finset.mem_biUnion.2 ⟨c, hc, hv⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem (Equiv.ofBijective g hgb) hvS]
  rfl

section Helpers

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- HELPER (f74-sph).  `Ξ(W)` is closed under subsets (it is the union of the powersets of its facets). -/
theorem mem_Xi_of_subset (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {s : Finset (XiVtx B)} (hs : s ∈ Xi cs χ ω k)
    {t : Finset (XiVtx B)} (hts : t ⊆ s) : t ∈ Xi cs χ ω k := by
  unfold Xi at hs ⊢
  obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.1 hs
  exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 (hts.trans (Finset.mem_powerset.1 hsf))⟩

end Helpers

section SphPerm

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem exists_perm_xiT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (hSym : XiSymAt cs χ ω k w) :
    ∃ π : XiVtx B ≃ XiVtx B, ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v := by
  exact exists_perm_of_image_eq (Xi cs χ ω k) (xiT χ w)
    (fun s hs t hts => mem_Xi_of_subset cs χ ω k hs hts) hSym

end SphPerm

end F74.SphPerm
