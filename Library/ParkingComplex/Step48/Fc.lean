/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Bw39
public import Library.ParkingComplex.Step48.Subw
public import Library.ParkingComplex.Step48.JvList
public import Library.ParkingComplex.Step48.ExApi
public import Library.ParkingComplex.Step48.Ec

@[expose] public section

/-!
# A set of roots is a reduced factor of the Coxeter element exactly when it is a clique

HAND PROOF. Let `f` be a set of almost positive roots and `u` the product of their reflections in the order of falling levels. The theorem `lemma_fc`
says that `u ≤_T c` and `ℓ_T(u) = |f|` hold together exactly when each two different roots of `f` are an edge. (⇒) Let `x` stand before `y` in the
list. The word is reduced, so the subword property (`Subw.subword`) gives `t_x t_y ≤_T u ≤_T c`, and the length of `t_x t_y` is `2`; so `y ≠ -x`, and
`exEdge_iff_of_le` gives the edge. (⇐) For each two roots of the list, the later one has the level that is not higher; the edge gives `B(x_a, b) = 0`
by `Ec.ec`. This is the hypothesis of `Bw39.bw39`, which gives `u ≤_T c` and `ℓ_T(u) = |f|`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Fc

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (⇒) of FC: a reduced JV word gives the EX edges along `jvList`. -/
theorem pairwise_exEdge_of_reduced [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs)
    (habs : absLe cs (jvProd χ f) (χ.prod true * χ.prod false))
    (hred : reflLength cs (jvProd χ f) = f.card) :
    (F48.JvList.jvList χ f).Pairwise (exEdge χ) := by
  have hroot : ∀ a ∈ F48.JvList.jvList χ f, a ∈ roots cs := fun a ha =>
    F48.RootApi.mem_roots_of_mem_aPos cs (hf ((F48.JvList.mem_jvList cs χ hL hf a).mp ha))
  have hts : ∀ t ∈ (F48.JvList.jvList χ f).map (rootRefl cs), cs.IsReflection t := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact F48.RootApi.isReflection_rootRefl cs (hroot a ha)
  have hprod : ((F48.JvList.jvList χ f).map (rootRefl cs)).prod = jvProd χ f :=
    (F48.JvList.jvProd_eq cs χ f).symm
  have hred' : reflLength cs ((F48.JvList.jvList χ f).map (rootRefl cs)).prod =
      ((F48.JvList.jvList χ f).map (rootRefl cs)).length := by
    rw [hprod, hred, List.length_map, F48.JvList.length_jvList cs χ hL hf]
  have hlev := F48.JvList.jvList_pairwise cs χ f
  rw [List.pairwise_iff_forall_sublist]
  intro x y hsub
  have hrel := hlev.sublist hsub
  rw [List.pairwise_pair] at hrel
  obtain ⟨p, q, hpq, hq, hyp, hxq⟩ := hrel
  have hxr : x ∈ roots cs := hroot x (hsub.subset (by simp))
  have hsub' : [rootRefl cs x, rootRefl cs y].Sublist
      ((F48.JvList.jvList χ f).map (rootRefl cs)) := hsub.map (rootRefl cs)
  obtain ⟨hl2, habs2⟩ := F48.Subw.subword cs _ _ hts hred' hsub'
  have hprod2 : ([rootRefl cs x, rootRefl cs y]).prod = rootRefl cs x * rootRefl cs y := by
    simp [List.prod_cons]
  rw [hprod2] at hl2 habs2
  have hl2' : reflLength cs (rootRefl cs x * rootRefl cs y) = 2 := by simpa using hl2
  rw [hprod] at habs2
  have habsc := F48.RlApi.absLe_trans cs habs2 habs
  have hyne : y ≠ -x := by
    intro h
    rw [h, F48.RootApi.rootRefl_neg cs hxr, F48.RootApi.rootRefl_mul_self cs hxr,
      F48.RlApi.reflLength_one] at hl2'
    omega
  have hex : exEdge χ y x :=
    (F48.ExApi.exEdge_iff_of_le cs χ hL hpq hq hyp hxq).mpr ⟨hyne, habsc⟩
  exact (F48.ExApi.exEdge_comm χ y x).mp hex

/-- (⇐) of FC: a clique gives BW 3.9's hypothesis along `jvList`. -/
theorem pairwise_form_of_clique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs)
    (hcl : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → exEdge χ a b) :
    (F48.JvList.jvList χ f).Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0) := by
  have hP := (F48.JvList.jvList_pairwise cs χ f).and (F48.JvList.jvList_nodup cs χ hL f)
  refine List.Pairwise.imp_of_mem ?_ hP
  intro a b ha hb hab'
  obtain ⟨⟨p, q, hpq, hq, hbp, haq⟩, hab⟩ := hab'
  have ha' : a ∈ f := (F48.JvList.mem_jvList cs χ hL hf a).mp ha
  have hb' : b ∈ f := (F48.JvList.mem_jvList cs χ hL hf b).mp hb
  have hex : exEdge χ b a := (F48.ExApi.exEdge_comm χ a b).mp (hcl a ha' b hb' hab)
  obtain ⟨hne, habs⟩ := (F48.ExApi.exEdge_iff_of_le cs χ hL hpq hq hbp haq).mp hex
  exact (F48.Ec.ec cs χ b a (F48.RootApi.mem_roots_of_mem_aPos cs (hf hb'))
    (F48.RootApi.mem_roots_of_mem_aPos cs (hf ha')) (Ne.symm hab) hne).mp habs

theorem lemma_fc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    (absLe cs (jvProd χ f) (χ.prod true * χ.prod false) ∧ reflLength cs (jvProd χ f) = f.card) ↔
      ∀ a ∈ f, ∀ b ∈ f, a ≠ b → exEdge χ a b := by
  constructor
  · rintro ⟨habs, hred⟩ a ha b hb hab
    have hP := pairwise_exEdge_of_reduced cs χ hL f hf habs hred
    exact @List.Pairwise.forall _ (exEdge χ) _ ⟨fun x y h => (F48.ExApi.exEdge_comm χ x y).mp h⟩ hP
      _ ((F48.JvList.mem_jvList cs χ hL hf a).mpr ha) _ ((F48.JvList.mem_jvList cs χ hL hf b).mpr hb) hab
  · intro hcl
    have hP := pairwise_form_of_clique cs χ hL f hf hcl
    have hroot : ∀ a ∈ F48.JvList.jvList χ f, a ∈ roots cs := fun a ha =>
      F48.RootApi.mem_roots_of_mem_aPos cs (hf ((F48.JvList.mem_jvList cs χ hL hf a).mp ha))
    obtain ⟨h1, h2⟩ := F48.Bw39.bw39 cs χ _ hroot hP
    refine ⟨?_, ?_⟩
    · rw [F48.JvList.jvProd_eq cs χ f]; exact h1
    · rw [F48.JvList.jvProd_eq cs χ f, h2, F48.JvList.length_jvList cs χ hL hf]

end F48.Fc
