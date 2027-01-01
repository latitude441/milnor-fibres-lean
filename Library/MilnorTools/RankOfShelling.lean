/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BTopEqBot
public import Library.ParkingComplex.Step4.RelChain

@[expose] public section

/-!
# The rank of the top homology of a shellable complex

HAND PROOF of `rank_of_shelling`: if `F_0, …, F_(N-1)` is a shelling of a finite complex `Y`, the rank of the top homology of `Y` over `ℤ` is the number of the facets whose least new face is the whole facet.
1. For a complex on a finite vertex type this is a theorem of the library (`SPHRZ.unitProof_SPHRZ`). Here the vertex type can be infinite, but `Y` has finitely many vertices. Let `Y'` be the same complex on the type of its vertices (`vrestr`). The image of `Y'` under the inclusion of the vertices is `Y` (`restr_image`).
2. (`sign_map`, `bd_comm`, `homology_map`) An injective map of the vertices that keeps the order keeps the signs in the boundary map. So it gives isomorphic chain complexes and isomorphic homology. The dimension is the same too (`dim_map`).
3. (`restr_shelling`) The facets of `Y`, read as sets of vertices of `Y'`, are a shelling of `Y'` with the same number of facets of the special kind.

FIDELITY. This is a support file. It states no printed result. `UNIT_SPHK` is a definition: it states this for the complexes `K(F, w)`, and this file does not prove it.
-/

namespace SPHK

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- For every finite irreducible Coxeter system with a bicolouring, `F` and `w`: `K(F, w)` has a shelling, and for every
shelling `Fc 0, ..., Fc (N-1)` of `K(F, w)` (SHL's definition) the rank of `H~_(dim K)(K(F, w); ℤ)` is `N(Fc)`, the number of
facets of the shelling whose least new face is the whole facet (TRE's `Nsph`). -/
def UNIT_SPHK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M →
    ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
      (∃ (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx B))), SHL.IsShelling (Kfw cs χ F w) N Fc) ∧
      ∀ (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx B))), SHL.IsShelling (Kfw cs χ F w) N Fc →
        Module.finrank ℤ (homology (Kfw cs χ F w) (dim (Kfw cs χ F w))) = LCTRE.Nsph (fun k : Fin N => Fc k)

end SPHK

namespace HXSPHKAux

open F1

section Map

variable {V V' : Type} [LinearOrder V] [LinearOrder V'] (f : V' ↪o V)

theorem sign_map (s : Finset V') (u : V') : sign (s.map f.toEmbedding) (f.toEmbedding u) = sign s u := by
  unfold sign
  rw [Finset.filter_map, Finset.card_map]
  rw [Finset.filter_congr (q := fun x => x < u) (fun x _ => by simp)]

theorem entry_map (s t : Finset V') :
    (∑ v ∈ s.map f.toEmbedding,
        if (s.map f.toEmbedding).erase v = t.map f.toEmbedding then sign (s.map f.toEmbedding) v else 0) =
      ∑ u ∈ s, if s.erase u = t then sign s u else 0 := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.map_erase, sign_map]
  by_cases hu : s.erase u = t
  · rw [if_pos (by rw [hu]), if_pos hu]
  · rw [if_neg (fun he => hu (Finset.map_injective _ he)), if_neg hu]

variable (X : Finset (Finset V'))

/-- The `n`-faces of `X` and of its image. -/
noncomputable def faceEq (n : ℤ) : faces X n ≃ faces (X.image (Finset.map f.toEmbedding)) n :=
  Equiv.ofBijective
    (fun s => ⟨s.1.map f.toEmbedding, by
      have h := s.2
      simp only [faces, Finset.mem_filter] at h ⊢
      exact ⟨Finset.mem_image_of_mem _ h.1, by rw [Finset.card_map]; exact h.2⟩⟩)
    ⟨fun a b hab => by
      apply Subtype.ext
      apply Finset.map_injective f.toEmbedding
      exact congrArg Subtype.val hab,
     fun t => by
      have h := t.2
      simp only [faces, Finset.mem_filter, Finset.mem_image] at h
      obtain ⟨⟨s, hs, hst⟩, hc⟩ := h
      refine ⟨⟨s, ?_⟩, Subtype.ext hst⟩
      simp only [faces, Finset.mem_filter]
      exact ⟨hs, by rw [← hst, Finset.card_map] at hc; exact hc⟩⟩

/-- The chain groups of `X` and of its image. -/
noncomputable def chEq (n : ℤ) : Chains X n ≃ₗ[ℤ] Chains (X.image (Finset.map f.toEmbedding)) n :=
  LinearEquiv.funCongrLeft ℤ ℤ (faceEq f X n).symm

theorem bd_comm (m n : ℤ) (c : Chains X m) :
    chEq f X n (bd X m n c) = bd (X.image (Finset.map f.toEmbedding)) m n (chEq f X m c) := by
  funext t'
  obtain ⟨t, rfl⟩ := (faceEq f X n).surjective t'
  simp only [chEq, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply]
  show (∑ s, bdMatrix X m n t s * c s) =
    ∑ s', bdMatrix (X.image (Finset.map f.toEmbedding)) m n (faceEq f X n t) s' * c ((faceEq f X m).symm s')
  rw [← (faceEq f X m).sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  rw [Equiv.symm_apply_apply]
  congr 1
  exact (entry_map f s.1 t.1).symm

theorem homology_map (i : ℤ) :
    Nonempty (homology X i ≃ₗ[ℤ] homology (X.image (Finset.map f.toEmbedding)) i) :=
  F4.RelChain.homologyLike_equiv _ _ _ _ (chEq f X (i + 1)) (chEq f X i) (chEq f X (i - 1))
    (fun x => bd_comm f X (i + 1) i x) (fun y => bd_comm f X i (i - 1) y)

theorem dim_map : dim (X.image (Finset.map f.toEmbedding)) = dim X := by
  have hs : (X.image (Finset.map f.toEmbedding)).sup Finset.card = X.sup Finset.card := by
    rw [Finset.sup_image]
    congr 1
    funext s
    simp
  unfold dim
  rw [hs]

end Map

section Sub

variable {V : Type} [LinearOrder V]

/-- The inclusion of the vertex subtype of `Y`. -/
abbrev vemb (Y : Finset (Finset V)) : {a // a ∈ Y.biUnion id} ↪o V := OrderEmbedding.subtype _

/-- A complex on its finite vertex subtype. -/
noncomputable def vrestr (Y : Finset (Finset V)) : Finset (Finset {a // a ∈ Y.biUnion id}) :=
  (Finset.univ : Finset (Finset {a // a ∈ Y.biUnion id})).filter
    (fun s => s.map (vemb Y).toEmbedding ∈ Y)

theorem map_sub (Y : Finset (Finset V)) (t : Finset V) (ht : ∀ v ∈ t, v ∈ Y.biUnion id) :
    (t.subtype (· ∈ Y.biUnion id)).map (vemb Y).toEmbedding = t :=
  Finset.subtype_map_of_mem ht

theorem face_sub (Y : Finset (Finset V)) {t : Finset V} (ht : t ∈ Y) : ∀ v ∈ t, v ∈ Y.biUnion id := by
  intro v hv
  rw [Finset.mem_biUnion]
  exact ⟨t, ht, hv⟩

theorem restr_image (Y : Finset (Finset V)) :
    (vrestr Y).image (Finset.map (vemb Y).toEmbedding) = Y := by
  ext t
  simp only [Finset.mem_image, vrestr, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hs
  · intro ht
    refine ⟨t.subtype (· ∈ Y.biUnion id), ?_, map_sub Y t (face_sub Y ht)⟩
    rw [map_sub Y t (face_sub Y ht)]
    exact ht

theorem restr_shelling (Y : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V) (h : SHL.IsShelling Y N Fc) :
    SHL.IsShelling (vrestr Y) N (fun i => (Fc i).subtype (· ∈ Y.biUnion id)) ∧
      LCTRE.Nsph (fun k : Fin N => (Fc k).subtype (· ∈ Y.biUnion id)) = LCTRE.Nsph (fun k : Fin N => Fc k) := by
  letI : DecidableEq {a // a ∈ Y.biUnion id} := fun a b => LinearOrder.toDecidableEq a b
  have hFY : ∀ i < N, Fc i ∈ Y := fun i hi => (h.2.1 (Fc i)).2 ⟨i, hi, subset_rfl⟩
  have hFc : ∀ i < N, ((Fc i).subtype (· ∈ Y.biUnion id)).map (vemb Y).toEmbedding = Fc i :=
    fun i hi => map_sub Y (Fc i) (face_sub Y (hFY i hi))
  have hmapsub : ∀ s t : Finset {a // a ∈ Y.biUnion id}, s.map (vemb Y).toEmbedding ⊆ t.map (vemb Y).toEmbedding ↔ s ⊆ t :=
    fun s t => Finset.map_subset_map
  have hdim : dim (vrestr Y) = dim Y := by
    rw [← dim_map (vemb Y) (vrestr Y), restr_image]
  refine ⟨⟨h.1, ?_, ?_, ?_⟩, ?_⟩
  · intro S
    simp only [vrestr, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.2.1]
    constructor
    · rintro ⟨i, hi, hS⟩
      refine ⟨i, hi, ?_⟩
      rw [← hFc i hi, hmapsub] at hS
      exact hS
    · rintro ⟨i, hi, hS⟩
      refine ⟨i, hi, ?_⟩
      rw [← hFc i hi, hmapsub]
      exact hS
  · intro i hi
    rw [hdim, ← h.2.2.1 i hi, ← hFc i hi, Finset.card_map]
  · intro i j hij hj
    have hi : i < N := by omega
    obtain ⟨hne, k, hk, hsub, x, hx, hker⟩ := h.2.2.2 i j hij hj
    have hkN : k < N := by omega
    have hxU : x ∈ Y.biUnion id := face_sub Y (hFY j hj) x hx
    refine ⟨fun he => hne (by rw [← hFc i hi, ← hFc j hj]; exact congrArg (Finset.map (vemb Y).toEmbedding) he),
      k, hk, ?_, ⟨x, hxU⟩, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_inter, Finset.mem_subtype, Finset.mem_subtype] at hy
      rw [Finset.mem_subtype]
      exact hsub (Finset.mem_inter.2 hy)
    · rw [Finset.mem_subtype]
      exact hx
    · ext y
      have hy := congrArg (fun s => (y : V) ∈ s) hker
      simp only [Finset.mem_inter, Finset.mem_erase, ne_eq, eq_iff_iff] at hy
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_subtype, ne_eq]
      rw [Subtype.ext_iff]
      exact hy
  · have hp : ∀ k : Fin N, IsLeast (LCTRE.New (fun k : Fin N => (Fc k).subtype (· ∈ Y.biUnion id)) k)
        ((Fc k).subtype (· ∈ Y.biUnion id)) ↔ IsLeast (LCTRE.New (fun k : Fin N => Fc k) k) (Fc k) := by
      intro k
      constructor
      · rintro ⟨⟨hmem, hnew⟩, hlow⟩
        refine ⟨⟨subset_rfl, fun j hj hsub => ?_⟩, fun τ hτ => ?_⟩
        · apply hnew j hj
          rw [← hmapsub, hFc k.1 k.2, hFc j.1 j.2]
          exact hsub
        · have hτU : ∀ v ∈ τ, v ∈ Y.biUnion id := fun v hv => face_sub Y (hFY k.1 k.2) v (hτ.1 hv)
          have h1 := hlow (show τ.subtype (· ∈ Y.biUnion id) ∈ LCTRE.New _ k from ⟨?_, fun j hj hsub => ?_⟩)
          · rw [← hmapsub, hFc k.1 k.2, map_sub Y τ hτU] at h1
            exact h1
          · rw [← hmapsub, hFc k.1 k.2, map_sub Y τ hτU]
            exact hτ.1
          · apply hτ.2 j hj
            rw [← hmapsub, hFc j.1 j.2, map_sub Y τ hτU] at hsub
            exact hsub
      · rintro ⟨⟨hmem, hnew⟩, hlow⟩
        refine ⟨⟨subset_rfl, fun j hj hsub => ?_⟩, fun τ hτ => ?_⟩
        · apply hnew j hj
          rw [← hmapsub, hFc k.1 k.2, hFc j.1 j.2] at hsub
          exact hsub
        · have h1 := hlow (show τ.map (vemb Y).toEmbedding ∈ LCTRE.New _ k from ⟨?_, fun j hj hsub => ?_⟩)
          · rw [← hFc k.1 k.2, hmapsub] at h1
            exact h1
          · dsimp only
            rw [← hFc k.1 k.2, hmapsub]
            exact hτ.1
          · apply hτ.2 j hj
            dsimp only at hsub
            rw [← hFc j.1 j.2, hmapsub] at hsub
            exact hsub
    unfold LCTRE.Nsph
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp k

/-- Every shellable complex, on any linearly ordered vertex type: the rank of its top integral homology is `Nsph`. -/
theorem rank_of_shelling (Y : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V) (h : SHL.IsShelling Y N Fc) :
    Module.finrank ℤ (homology Y (dim Y)) = LCTRE.Nsph (fun k : Fin N => Fc k) := by
  obtain ⟨hsh, hN⟩ := restr_shelling Y N Fc h
  have hR := (SPHRZ.unitProof_SPHRZ _ (vrestr Y) N _ hsh).2.2.2
  rw [hN] at hR
  rw [← hR]
  have hdim : dim (vrestr Y) = dim Y := by
    rw [← dim_map (vemb Y) (vrestr Y), restr_image]
  obtain ⟨e⟩ := homology_map (vemb Y) (vrestr Y) (dim (vrestr Y))
  rw [e.finrank_eq, restr_image, hdim]

end Sub

end HXSPHKAux
