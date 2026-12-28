/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Excision
public import Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Functoriality
public import Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Small.Relative
public import Library.ThirdParty.Algebra.Homology.ModuleCat.QuasiIso
public import Library.ThirdParty.Algebra.Homology.ComplexShape.Basic
public import Library.ThirdParty.Topology.Closure

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Twisted/Excision.lean). -/

public section

noncomputable section

open CategoryTheory Topology Simplicial

universe u v w

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R]

section OpenCover

variable {P P' : TopPair.{v}} (f : P ⟶ P') (L : LocalCoefficientSystem.{u, v, max v w} R P'.fst)

/-- If each member of a family of subsets lies in the target subspace or in the image of an
embedding of ambient spaces, every chain subordinate to the family is the sum of a pushforward
and a chain supported in the target subspace. -/
private lemma smallTwistedChains_le_range_sup (hf : IsEmbedding (Hom.fst f)) {ι : Type*}
    (U : ι → Set P'.fst)
    (hUf : ∀ i, U i ⊆ Set.range P'.map ∨ U i ⊆ Set.range (Hom.fst f)) (n : ℕ) :
    smallTwistedChains L U n ≤
      LinearMap.range ((LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n).hom ⊔
        smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) n := by
  rw [smallTwistedChains_eq_iSup]
  refine iSup_le fun i ↦ ?_
  rcases hUf i with h | h
  · exact (smallTwistedChains_mono L _ _ id (fun _ ↦ h) n).trans le_sup_right
  · rw [range_twistedChainComplexMap_f _ L hf.isInducing]
    exact (smallTwistedChains_mono L _ _ id (fun _ ↦ h) n).trans le_sup_left

variable (hf : IsEmbedding (Hom.fst f))
  (hsnd : ∀ x, Hom.fst f x ∈ Set.range P'.map → x ∈ Set.range P.map)
  {ι : Type*} (U : ι → Set P'.fst) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
  (hUf : ∀ i, U i ⊆ Set.range P'.map ∨ U i ⊆ Set.range (Hom.fst f))

include hf hsnd hU hcov hUf in
/-- Surjectivity half of excision: every relative cycle of the target pair is homologous to the
image of a relative cycle of the source pair. -/
private lemma exists_sub_twistedChainComplexMap_f_eq_d {n : ℕ} (y : (P'.twistedChainComplex L).X n)
    (hy : (P'.twistedChainComplex L).d n (n - 1) y = 0) :
    ∃ x : (P.twistedChainComplex ((pullback (Hom.fst f).hom).obj L)).X n,
      (P.twistedChainComplex _).d n (n - 1) x = 0 ∧
        ∃ b : (P'.twistedChainComplex L).X (n + 1),
          (P'.twistedChainComplex L).d (n + 1) n b = y - (twistedChainComplexMap f L).f n x := by
  have : Mono (Hom.fst f) := (TopCat.mono_iff_injective _).2 hf.injective
  obtain ⟨c, rfl⟩ := P'.twistedChainComplexπ_f_surjective L y
  obtain ⟨N, hN⟩ := exists_iterate_twistedSubdivision_small L U hU hcov c
  obtain ⟨_, ⟨a, rfl⟩, b, hb, hab⟩ :=
    Submodule.mem_sup.1 (smallTwistedChains_le_range_sup f L hf U hUf n (hN N le_rfl))
  have hb₀ := (P'.twistedChainComplexπ_f_apply_eq_zero_iff L b).2 hb
  have hdb : L.twistedChainComplex.d n (n - 1) b ∈
      smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) (n - 1) := by
    rw [← twistedChainComplexπ_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply, hb₀,
      map_zero]
  have hdc : L.twistedChainComplex.d n (n - 1) c ∈
      smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) (n - 1) := by
    rw [← twistedChainComplexπ_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply]
    exact hy
  refine ⟨(P.twistedChainComplexπ _).f n a, ?_,
    (P'.twistedChainComplexπ L).f (n + 1)
      (((twistedSubdivisionHomotopy L).idPow N).hom n (n + 1) c), ?_⟩
  · rw [HomologicalComplex.Hom.comm_apply]
    refine twistedChainComplexMap_f_injective f L hsnd (n - 1) ?_
    rw [map_zero, twistedChainComplexMap_f_twistedChainComplexπ_f_apply,
      twistedChainComplexπ_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply,
      eq_sub_of_add_eq hab, map_sub, HomologicalComplex.Hom.comm_apply]
    exact sub_mem (iterate_twistedSubdivision_mem_smallTwistedChains L _ hdc N) hdb
  · rw [← twistedChainComplexπ_f_sub_iterate_twistedSubdivision P' L c hy N,
      twistedChainComplexMap_f_twistedChainComplexπ_f_apply, ← hab, map_add, hb₀, add_zero]

include hf hsnd hU hcov hUf in
/-- Injectivity half of excision: a relative cycle of the source pair whose image bounds in the
target pair already bounds in the source pair. -/
private lemma exists_d_eq_of_twistedChainComplexMap_f_eq_d {n : ℕ}
    (x : (P.twistedChainComplex ((pullback (Hom.fst f).hom).obj L)).X n)
    (hx : (P.twistedChainComplex _).d n (n - 1) x = 0) (b : (P'.twistedChainComplex L).X (n + 1))
    (hb : (P'.twistedChainComplex L).d (n + 1) n b = (twistedChainComplexMap f L).f n x) :
    ∃ a, (P.twistedChainComplex _).d (n + 1) n a = x := by
  have : Mono (Hom.fst f) := (TopCat.mono_iff_injective _).2 hf.injective
  obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective _ x
  obtain ⟨w, rfl⟩ := P'.twistedChainComplexπ_f_surjective L b
  obtain ⟨N, hN⟩ := exists_iterate_twistedSubdivision_small L U hU hcov w
  obtain ⟨_, ⟨w₁, rfl⟩, w₂, hw₂, hw⟩ :=
    Submodule.mem_sup.1 (smallTwistedChains_le_range_sup f L hf U hUf (n + 1) (hN N le_rfl))
  have he : L.twistedChainComplex.d (n + 1) n w -
      (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n a ∈
        smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) n := by
    rw [← twistedChainComplexπ_f_apply_eq_zero_iff, map_sub, ← HomologicalComplex.Hom.comm_apply,
      hb, twistedChainComplexMap_f_twistedChainComplexπ_f_apply, sub_self]
  have key : (P.twistedChainComplexπ _).f n
      (((pullback (Hom.fst f).hom).obj L).twistedChainComplex.d (n + 1) n w₁) =
        (P.twistedChainComplexπ _).f n
          ((End.of (twistedSubdivisionChainMap ((pullback (Hom.fst f).hom).obj L)) ^ N).asHom.f n
            a) := by
    rw [← sub_eq_zero, ← map_sub]
    refine twistedChainComplexMap_f_injective f L hsnd n ?_
    rw [map_zero, twistedChainComplexMap_f_twistedChainComplexπ_f_apply,
      twistedChainComplexπ_f_apply_eq_zero_iff]
    have : (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n
        (((pullback (Hom.fst f).hom).obj L).twistedChainComplex.d (n + 1) n w₁ -
          (End.of (twistedSubdivisionChainMap ((pullback (Hom.fst f).hom).obj L)) ^ N).asHom.f n
            a) =
        (End.of (twistedSubdivisionChainMap L) ^ N).asHom.f n
            (L.twistedChainComplex.d (n + 1) n w -
              (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n a) -
          L.twistedChainComplex.d (n + 1) n w₂ := by
      rw [map_sub, map_sub, ← HomologicalComplex.Hom.comm_apply,
        twistedChainComplexMap_f_iterate_twistedSubdivision, ← HomologicalComplex.Hom.comm_apply,
        ← hw, map_add]
      abel
    rw [this]
    exact sub_mem (iterate_twistedSubdivision_mem_smallTwistedChains L _ he N)
      (d_mem_smallTwistedChains L _ hw₂)
  refine ⟨(P.twistedChainComplexπ _).f (n + 1)
      (((twistedSubdivisionHomotopy _).idPow N).hom n (n + 1) a) +
    (P.twistedChainComplexπ _).f (n + 1) w₁, ?_⟩
  rw [map_add, ← twistedChainComplexπ_f_sub_iterate_twistedSubdivision P _ a hx N,
    HomologicalComplex.Hom.comm_apply, key, sub_add_cancel]

include hf hsnd hU hcov hUf in
/-- **Excision for relative singular homology with local coefficients.** Let `f : P ⟶ P'` be a
map of topological pairs which is an embedding on ambient spaces and whose subspace is the full
preimage of the subspace of `P'`. If the ambient space of `P'` has an open cover each of whose
members lies in the subspace of `P'` or in the image of `f`, then `f` induces a
quasi-isomorphism of relative twisted chain complexes, for every local coefficient system on the
ambient space of `P'`. -/
theorem quasiIso_twistedChainComplexMap_of_open_cover : QuasiIso (twistedChainComplexMap f L) := by
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n := n) (p := n + 1) (m := n - 1) (by simp)
    (ChainComplex.next_nat n)]
  exact ⟨fun y hy ↦ exists_sub_twistedChainComplexMap_f_eq_d f L hf hsnd U hU hcov hUf y hy,
    fun x hx b hb ↦
      exists_d_eq_of_twistedChainComplexMap_f_eq_d f L hf hsnd U hU hcov hUf x hx b hb⟩

include hf hsnd hU hcov hUf in
/-- **Excision for relative singular homology with local coefficients**, on homology: under the
hypotheses of `TopPair.quasiIso_twistedChainComplexMap_of_open_cover`, the map of pairs induces
isomorphisms on relative twisted homology in every degree. -/
theorem isIso_twistedHomologyMap_of_open_cover (n : ℕ) : IsIso (twistedHomologyMap f L n) := by
  have := quasiIso_twistedChainComplexMap_of_open_cover f L hf hsnd U hU hcov hUf
  infer_instance

end OpenCover

end TopPair
