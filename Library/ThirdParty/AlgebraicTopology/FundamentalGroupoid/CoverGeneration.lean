/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Basic
public import Library.MilnorBase.ThirdParty.PathHomotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/FundamentalGroupoid/CoverGeneration.lean). -/

public section

open CategoryTheory Set Topology

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U : ι → Set X}

namespace TauCeti

namespace FundamentalGroupoid

open _root_.FundamentalGroupoid

/-- A path class whose representative has range in `U i` lies in the image of the inclusion
functor of `U i`. -/
private theorem mk_mem_iSup_im {x y : X} (γ : Path x y) {i : ι} (hγ : range γ ⊆ U i) :
    (Path.Homotopic.Quotient.mk γ : mk x ⟶ mk y) ∈
      (⨆ j, Subgroupoid.im (map (ContinuousMap.subtypeVal (U j)))
        (ContinuousMap.fundamentalGroupoid_map_obj_injective
          (ContinuousMap.subtypeVal (U j)) Subtype.val_injective)).arrows (mk x) (mk y) := by
  refine (Subgroupoid.le_iff _ _).1 (le_iSup (fun j ↦ Subgroupoid.im
    (map (ContinuousMap.subtypeVal (U j)))
      (ContinuousMap.fundamentalGroupoid_map_obj_injective
        (ContinuousMap.subtypeVal (U j)) Subtype.val_injective)) i) ?_
  have hmem : ∀ t, γ t ∈ U i := fun t ↦ hγ ⟨t, rfl⟩
  have hx : x ∈ U i := γ.source ▸ hmem 0
  have hy : y ∈ U i := γ.target ▸ hmem 1
  have h := Subgroupoid.Map.Arrows.im (φ := map (ContinuousMap.subtypeVal (U i)))
    (hφ := ContinuousMap.fundamentalGroupoid_map_obj_injective
      (ContinuousMap.subtypeVal (U i)) Subtype.val_injective) (S := ⊤)
    (Path.Homotopic.Quotient.mk (γ.codRestrict (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hmem)) trivial
  rw [map_map, ← Path.Homotopic.Quotient.mk_map] at h
  have hp : (γ.codRestrict (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hmem).map
      (ContinuousMap.subtypeVal (U i)).continuous = γ :=
    Path.map_codRestrict (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) γ hmem
  rw [hp] at h
  exact h

/-- A concatenation of paths, each with range in some `U i`, lies in the subgroupoid generated
by the images of the inclusion functors. -/
private theorem mk_concat_mem_iSup_im (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) {n : ℕ} (p : Fin (n + 1) → X)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) (hF : ∀ k, ∃ i, range (F k) ⊆ U i) :
    (Path.Homotopic.Quotient.mk (Path.concat p F) : mk (p 0) ⟶ mk (p (Fin.last n))) ∈
      (⨆ j, Subgroupoid.im (map (ContinuousMap.subtypeVal (U j)))
        (ContinuousMap.fundamentalGroupoid_map_obj_injective
          (ContinuousMap.subtypeVal (U j)) Subtype.val_injective)).arrows
        (mk (p 0)) (mk (p (Fin.last n))) := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := hU (p 0)
    rw [Path.concat_zero]
    exact mk_mem_iSup_im _ (by simpa using mem_of_mem_nhds hi)
  | succ n ih =>
    obtain ⟨i, hi⟩ := hF (Fin.last n)
    rw [Path.concat_succ]
    exact Subgroupoid.mul _ (ih (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc) fun k ↦ hF k.castSucc)
      (mk_mem_iSup_im _ hi)

/-- **Generation half of the groupoid van Kampen theorem.** If every point of `X` has some `U i`
as a neighbourhood, then the images of the inclusion functors
`FundamentalGroupoid (U i) ⥤ FundamentalGroupoid X` generate the fundamental groupoid of `X`:
every morphism is a composite of morphisms coming from the sets `U i`. -/
theorem iSup_im_map_subtypeVal_eq_top (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) :
    ⨆ i, Subgroupoid.im (map (ContinuousMap.subtypeVal (U i)))
      (ContinuousMap.fundamentalGroupoid_map_obj_injective
        (ContinuousMap.subtypeVal (U i)) Subtype.val_injective) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨⟨x⟩, ⟨y⟩, f⟩ -
  induction f using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨n, t, ht0, htn, -, ht⟩ := γ.exists_monotone_range_subpath_subset fun s ↦ by
    obtain ⟨i, hi⟩ := hU (γ s)
    exact ⟨i, γ.continuous.continuousAt.preimage_mem_nhds hi⟩
  have hsub := mk_concat_mem_iSup_im hU (γ ∘ t) (fun k ↦ γ.subpath (t k.castSucc) (t k.succ)) ht
  rw [Path.Homotopic.Quotient.eq.2 (Path.Homotopic.concat_subpath γ t)] at hsub
  have hγ : ∀ (a b : I) (ha : a = 0) (hb : b = 1),
      γ = (γ.subpath a b).cast (by simp [ha]) (by simp [hb]) := by
    rintro _ _ rfl rfl
    rw [Path.subpath_zero_one]
    rfl
  rw [hγ _ _ ht0 htn, Path.Homotopic.Quotient.mk_cast]
  exact (Path.Homotopic.Quotient.cast_mem_arrows_iff _ _ _).2 hsub

end FundamentalGroupoid

end TauCeti
