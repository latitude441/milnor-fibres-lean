/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NumberEqAbs
public import Library.MilnorTools.SameFaceCoefficients
public import Library.ThirdParty.Topology.Homotopy.Extension.Collapse
public import Library.ThirdParty.Topology.Homotopy.Extension.CWComplex
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

@[expose] public section

/-!
# Two models of the geometric realization

HAND PROOF. (1) `mem_R_iff`: a point of the coordinate model is a function on the vertices with values `≥ 0`, with sum 1, whose support is a face. (2) `crd`: extend the coordinates of a point of the library's realization by 0. This map is continuous and one to one, and its image is the coordinate model (`crd_range`).
The source is compact and the target is a Hausdorff space, so the map is a homeomorphism onto the coordinate model (`realHomeo`). So the realization is compact, and a subcomplex gives a closed set. (3) `relabel`: for a one-to-one renaming `f` of the vertices, `t ↦ t ∘ f` and the extension by 0 are continuous and inverse to each other.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace S9Top

open Finset F1 Topology

open scoped ContinuousMap

variable {V : Type} [DecidableEq V]

/-- The realization in coordinates. -/
abbrev R {V : Type} (K : Finset (Finset V)) : Type := ↥(P5C511S.Realization K)

theorem mem_R_iff {K : Finset (Finset V)} (hK : IsComplex K) (t : V → ℝ) :
    t ∈ P5C511S.Realization K ↔ (∀ a, 0 ≤ t a) ∧ ∃ s ∈ K, (∀ a, t a ≠ 0 ↔ a ∈ s) ∧ ∑ a ∈ s, t a = 1 := by
  constructor
  · rintro ⟨h0, s, hs, hz, h1⟩
    refine ⟨h0, s.filter (fun a => t a ≠ 0), hK.2 s hs _ (Finset.filter_subset _ _), fun a => ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨fun h => ⟨by by_contra h'; exact h (hz a h'), h⟩, fun h => h.2⟩
    · rw [Finset.sum_filter_ne_zero, h1]
  · rintro ⟨h0, s, hs, hz, h1⟩
    exact ⟨h0, s, hs, fun a ha => by by_contra h; exact ha ((hz a).1 h), h1⟩

/-- The coordinates of a point of the library realization, extended by zero. -/
noncomputable def crd (K : Finset (Finset V)) (x : P7C55S.Realization K) : V → ℝ :=
  fun v => if h : v ∈ K.biUnion id then x.val ⟨v, h⟩ else 0

theorem crd_cont (K : Finset (Finset V)) : Continuous (crd K) := by
  refine continuous_pi fun v => ?_
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp only [h, dite_true]
    exact (continuous_apply (⟨v, h⟩ : {v // v ∈ K.biUnion id})).comp
      (AbstractSimplicialComplex.continuous_realization_coe (P7C55S.complexOf K))
  · simp only [h, dite_false]
    exact continuous_const

theorem crd_inj (K : Finset (Finset V)) : Function.Injective (crd K) := by
  intro x y h
  refine Subtype.ext (Finsupp.ext fun v => ?_)
  have := congrFun h v.1
  simpa [crd, v.2] using this

theorem crd_supp (K : Finset (Finset V)) (x : P7C55S.Realization K) (v : V) :
    crd K x v ≠ 0 ↔ ∃ h : v ∈ K.biUnion id, (⟨v, h⟩ : {v // v ∈ K.biUnion id}) ∈ x.val.support := by
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp [h]
  · simp [h]

theorem crd_range {K : Finset (Finset V)} (hK : IsComplex K) : Set.range (crd K) = P5C511S.Realization K := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨-, σ, hσ, h⟩ := AbstractSimplicialComplex.support_mem _ x
    refine ⟨fun a => ?_, σ, hσ, fun a ha => ?_, ?_⟩
    · unfold crd
      split_ifs with ha
      · exact AbstractSimplicialComplex.Realization.nonneg _ x _
      · exact le_rfl
    · by_contra hne
      obtain ⟨h1, h2⟩ := (crd_supp K x a).1 hne
      exact ha (h _ h2)
    · have e1 : ∑ v ∈ σ.subtype (· ∈ K.biUnion id), x.val v = 1 := by
        rw [← AbstractSimplicialComplex.Realization.sum_eq_one _ x]
        exact (Finsupp.sum_of_support_subset x.val (s := σ.subtype (· ∈ K.biUnion id))
          (fun v hv => Finset.mem_subtype.2 (h v hv)) (fun _ r => r) (fun _ _ => rfl)).symm
      have e2 := Finset.sum_subtype_of_mem (s := σ) (p := (· ∈ K.biUnion id)) (crd K x)
        (fun a ha => Finset.mem_biUnion.2 ⟨σ, hσ, ha⟩)
      rw [← e2, ← e1]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [crd, v.2, dite_true]
  · intro ht
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK t).1 ht
    let f : {v // v ∈ K.biUnion id} →₀ ℝ := Finsupp.equivFunOnFinite.symm fun w => t w.1
    have hfs : f.support = s.subtype (· ∈ K.biUnion id) := by
      ext w
      simp [f, hz]
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at h1
    have hface : s.subtype (· ∈ K.biUnion id) ∈ P7C55S.complexOf K := by
      refine ⟨?_, s, hs, fun v hv => Finset.mem_subtype.1 hv⟩
      obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, Finset.mem_biUnion.2 ⟨s, hs, ha⟩⟩, Finset.mem_subtype.2 ha⟩
    have hf : f ∈ (AbstractSimplicialComplex.standardGeometricComplex (P7C55S.complexOf K)).space := by
      refine AbstractSimplicialComplex.mem_realization_iff.2 ⟨_, hface, ?_⟩
      have e2 := Finset.sum_subtype_of_mem (s := s) (p := (· ∈ K.biUnion id)) t
        (fun a ha => Finset.mem_biUnion.2 ⟨s, hs, ha⟩)
      have e3 : f.sum (fun _ r => r) = 1 := by
        rw [Finsupp.sum, hfs, ← h1, ← e2]
        rfl
      have := (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := s.subtype (· ∈ K.biUnion id)) (x := f)).2
        ⟨fun w => h0 w.1, e3, hfs.le⟩
      convert this using 2
      ext w
      simp
    refine ⟨⟨f, hf⟩, funext fun v => ?_⟩
    unfold crd
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_biUnion.2 ⟨s, hs, (hz v).1 (Ne.symm hne)⟩)

/-- The library realization of a finite complex is the coordinate model. -/
noncomputable def realHomeo {K : Finset (Finset V)} (hK : IsComplex K) : P7C55S.Realization K ≃ₜ R K :=
  ((crd_cont K).isClosedEmbedding (crd_inj K)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (crd_range hK))

theorem R_compact {K : Finset (Finset V)} (hK : IsComplex K) : CompactSpace (R K) :=
  (realHomeo hK).compactSpace

theorem R_closed {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) :
    IsClosed ({x : R K | x.1 ∈ P5C511S.Realization L}) := by
  have := R_compact hL
  have h : IsClosed (P5C511S.Realization L) := (isCompact_iff_compactSpace.2 this).isClosed
  exact h.preimage continuous_subtype_val

end S9Top

namespace S9Top

open Finset F1 Topology

open scoped ContinuousMap

section Relabel

variable {V U : Type} [DecidableEq V] [DecidableEq U]

theorem relabel_mem {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) (t : U → ℝ)
    (ht : t ∈ P5C511S.Realization (K.image fun s => s.image f)) :
    (fun v => t (f v)) ∈ P5C511S.Realization K ∧ ∀ u, u ∉ Set.range f → t u = 0 := by
  obtain ⟨h0, s', hs', hz, h1⟩ := ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
  refine ⟨⟨fun v => h0 _, s, hs, fun v hv => hz _ fun h => ?_, ?_⟩, fun u hu => hz u fun h => ?_⟩
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
    exact hv (hf e ▸ hw)
  · rw [← h1, Finset.sum_image fun a _ b _ h => hf h]
  · obtain ⟨w, -, e⟩ := Finset.mem_image.1 h
    exact hu ⟨w, e⟩

theorem relabel_ext {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) (t : V → ℝ) (ht : t ∈ P5C511S.Realization K) :
    Function.extend f t 0 ∈ P5C511S.Realization (K.image fun s => s.image f) := by
  obtain ⟨h0, s, hs, hz, h1⟩ := ht
  refine ⟨fun u => ?_, s.image f, Finset.mem_image_of_mem _ hs, fun u hu => ?_, ?_⟩
  · by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hf.extend_apply]; exact h0 v
    · rw [Function.extend_apply' _ _ _ h]; exact le_rfl
  · by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hf.extend_apply]
      exact hz v fun h => hu (Finset.mem_image_of_mem _ h)
    · rw [Function.extend_apply' _ _ _ h]; rfl
  · rw [Finset.sum_image fun a _ b _ h => hf h, ← h1]
    exact Finset.sum_congr rfl fun v _ => hf.extend_apply _ _ _

/-- Renaming the vertices does not change the realization. -/
noncomputable def relabel {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) :
    R (K.image fun s => s.image f) ≃ₜ R K where
  toFun t := ⟨fun v => t.1 (f v), (relabel_mem hf K t.1 t.2).1⟩
  invFun t := ⟨Function.extend f t.1 0, relabel_ext hf K t.1 t.2⟩
  left_inv t := by
    refine Subtype.ext (funext fun u => ?_)
    by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      exact hf.extend_apply _ _ _
    · refine (Function.extend_apply' _ _ _ h).trans ?_
      exact ((relabel_mem hf K t.1 t.2).2 u h).symm
  right_inv t := Subtype.ext (funext fun v => hf.extend_apply _ _ _)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply (f v)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      simp only [hf.extend_apply]
      exact (continuous_apply v).comp continuous_subtype_val
    · simp only [Function.extend_apply' _ _ _ h]
      exact continuous_const

end Relabel

end S9Top
