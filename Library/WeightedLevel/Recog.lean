/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies).

The proofs of `weak_of_hom` and `weak_wedge` are trimmed and changed copies of proofs in the PaperLib library:
Copyright (c) 2026 Google LLC (DeepMind formal papers, PaperLib). Released under Apache 2.0 license.
Source: github.com/google-deepmind/formal-papers, files PaperLib/AlgebraicTopology/Homotopy/HomologyWhitehead.lean and PaperLib/AlgebraicTopology/Sphere/MooreBouquet.lean; the copies in this repository are
`Library/ThirdParty/Extra/HomWh.lean` and `Library/ThirdParty/Extra/Bouq.lean`. Changed: the last step, which needs a target of CW type, is left out.
-/
module

import all Library.ThirdParty.Extra.HomWh
import all Library.ThirdParty.Extra.Bouq
public import Library.ThirdParty.Extra.Bouq
public import Library.ThirdParty.Extra.HomWh

public section

/-!
# A space that is dominated by a CW complex and has the homology of a wedge of spheres

`weak_of_hom` and `weak_wedge` are the theorems of `Library/ThirdParty/Extra/HomWh.lean` and `Bouq.lean` (PaperLib, Apache-2.0, trimmed and
changed copies) without the last step, so that the target needs no CW type. `dom_wedge`: a simply connected space `X` with the homology of a
wedge of `d`-spheres, `d ≥ 2`, that is a homotopy retract of a space `K` of CW type, is homotopy equivalent to the wedge.

HAND PROOF of `dom_wedge`. Let `f : W → X` be the weak equivalence from the wedge, `i : X → K`, `p : K → X` with `p i ≃ 1`. Lift `p` to `q : K → W`
with `f q ≃ p`. Let `r = q i`. Then `f r ≃ 1`, and `f (r f) ≃ f`, so `r f ≃ 1`, because `W` has CW type.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Topology Topology.RelCWComplex Metric Set Module
open scoped Topology.Homotopy ContinuousMap MonoidalCategory
open TauCeti ContinuousMap TopCat

namespace WLevel
universe w u

/-- a map of simply connected spaces that is bijective on integral homology in the degrees `≥ 2` is a weak homotopy equivalence -/
theorem weak_of_hom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] (f : C(X, Y)) (hbij : ∀ k ≥ 2, Function.Bijective (f.singularHomologyMap ℤ k)) :
    f.IsWeakHomotopyEquivalence := by
  have hiso : ∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)) := by
    intro k
    rcases lt_or_ge k 2 with hk | hk
    · interval_cases k
      · exact isIso_singularHomology_zero_of_pathConnected (ModuleCat.of ℤ ℤ) f
      · exact isIso_singularHomology_one_of_simplyConnected ℤ f
    · exact (ConcreteCategory.isIso_iff_bijective _).2 (hbij k hk)
  have hwe : f.IsWeakHomotopyEquivalence := by
    rw [isWeakHomotopyEquivalence_iff_forall_isNConnected]
    intro n
    have hmax : f.IsNConnected (max n 2) := by
      have := hiso (max n 2)
      exact isNConnected_of_singularHomology_ring ℤ (le_max_right n 2) (fun k _ => hiso k) inferInstance
        fun _ _ b m h₀ h ↦ RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected b (n := m) h₀ h
    exact hmax.mono (le_max_left n 2)
  exact hwe

/-- the weak equivalence from a wedge of spheres -/
theorem weak_wedge {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (n : ℕ) {J : Type}
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)))
    (e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) ≃ₗ[ℤ] (J →₀ ℤ)) :
    ∃ f : C(TopCat.sphereWedge.{0} (fun _ : J ↦ n + 2), X), f.IsWeakHomotopyEquivalence := by
  classical
  let ZZ := ModuleCat.of ℤ ℤ
  let W := TopCat.sphereWedge.{0} (fun _ : J ↦ n + 2)
  have hW_sc : SimplyConnectedSpace W := simplyConnectedSpace_sphereWedge_const J (by omega)
  have hW_cw : TauCeti.CWType W := cwType_sphereWedge (fun _ : J ↦ n + 2)
  have hX_conn : TopologicalSpace.IsNConnected (n + 1) X :=
    (TopologicalSpace.isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace
      (X := X) (n := n + 1) (by omega)).2 fun k hk1 hk2 ↦ hzero k hk1 (by omega)
  let x₀ : X := Classical.arbitrary X
  have hsub : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x₀) :=
    fun k hk ↦ hX_conn.subsingleton_homotopyGroup (by omega) x₀
  choose g hg_base hg_hom using fun j : J ↦
    exists_pointed_sphere_map_homology hsub (e.symm (Finsupp.single j 1))
  let f : C(W, X) := TauCeti.WedgeSum.lift g x₀ hg_base
  have hiso : ∀ k ≥ 2,
      IsIso (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) k).obj ZZ).map (TopCat.ofHom f)) := by
    intro k hk
    by_cases hkd : k = n + 2
    · subst hkd
      let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj ZZ
      let isoS := TauCeti.reducedSingularHomologyTopCatSphereIso ZZ (n + 2)
      let isoW := reducedSingularHomologySphereWedgeIso ZZ (fun _ : J ↦ n + 2) (n + 2)
      let isoSucc := (TauCeti.reducedSingularHomologySuccIso ZZ (n + 1)).app W
      let preIso : (∐ fun _ : J ↦ ZZ) ≅ H.obj W :=
        Sigma.mapIso (fun _ : J ↦ isoS.symm) ≪≫ isoW.symm ≪≫ isoSucc
      let targetIso : (∐ fun _ : J ↦ ZZ) ≅ H.obj (TopCat.of X) :=
        ModuleCat.coprodIsoDirectSum (fun _ : J ↦ ZZ) ≪≫
          (finsuppLEquivDirectSum ℤ ℤ J).symm.toModuleIso ≪≫ e.symm.toModuleIso
      have hEq : preIso.hom ≫ H.map (TopCat.ofHom f) = targetIso.hom := by
        apply Sigma.hom_ext
        intro j
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have hL : (Sigma.ι (fun _ : J ↦ ZZ) j ≫ preIso.hom ≫ H.map (TopCat.ofHom f)).hom 1 =
            e.symm (Finsupp.single j 1) := by
          have hfac : Sigma.ι (fun _ : J ↦ ZZ) j ≫ preIso.hom ≫ H.map (TopCat.ofHom f) =
              isoS.inv ≫ (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app
                (TopCat.sphere.{0} (n + 2)) ≫ H.map (TopCat.ofHom (g j)) := by
            simp only [preIso, Iso.trans_hom, Category.assoc]
            rw [reassoc_of% (Sigma.ι_mapIso_hom (fun _ : J ↦ isoS.symm) j)]
            simp only [Iso.symm_hom]
            rw [reducedSingularHomologySphereWedgeIso_inv, Sigma.ι_comp_desc_assoc]
            have hnat := (TauCeti.reducedSingularHomologyι ZZ (n + 2)).naturality
              (sphereWedgeIncl (fun _ : J ↦ n + 2) j)
            have hsucc : isoSucc.hom = (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app W :=
              congrArg (fun α ↦ α.app W) (TauCeti.reducedSingularHomologySuccIso_hom ZZ (n + 1))
            rw [hsucc, reassoc_of% hnat]
            have hgf : sphereWedgeIncl (fun _ : J ↦ n + 2) j ≫ TopCat.ofHom f =
                TopCat.ofHom (g j) := by
              ext z
              change f (sphereWedgeIncl (fun _ : J ↦ n + 2) j z) = g j z
              rw [sphereWedgeIncl_apply]
              exact TauCeti.WedgeSum.lift_incl g x₀ hg_base j z
            exact congrArg
              (isoS.inv ≫ (TauCeti.reducedSingularHomologyι ZZ (n + 2)).app
                (TopCat.sphere.{0} (n + 2)) ≫ ·)
              ((H.map_comp _ _).symm.trans (congrArg H.map hgf))
          rw [hfac, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
            LinearMap.comp_apply]
          exact hg_hom j
        have hR : (Sigma.ι (fun _ : J ↦ ZZ) j ≫ targetIso.hom).hom 1 =
            e.symm (Finsupp.single j 1) := by
          simp only [targetIso, Iso.trans_hom]
          rw [reassoc_of% (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : J ↦ ZZ) j)]
          change e.symm ((finsuppLEquivDirectSum ℤ ℤ J).symm
            (DirectSum.lof ℤ J (fun _ ↦ ℤ) j 1)) = _
          rw [finsuppLEquivDirectSum_symm_lof]
        exact hL.trans hR.symm
      have : IsIso (preIso.hom ≫ H.map (TopCat.ofHom f)) := by
        rw [hEq]; infer_instance
      exact IsIso.of_isIso_fac_left hEq
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hW_zero :
          IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj ZZ).obj W) :=
        (isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := ℤ)
          (dim := fun _ : J ↦ n + 2) (q := m + 1) (fun _ ↦ Ne.symm hkd)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso ZZ m).app W).symm
      have hX_zero := hzero (m + 1) hk hkd
      exact ⟨0, hW_zero.eq_of_src _ _, hX_zero.eq_of_src _ _⟩
  refine ⟨f, weak_of_hom f fun k hk => (ConcreteCategory.isIso_iff_bijective _).1 (hiso k hk)⟩

/-- **recognition of a wedge by domination** -/
theorem dom_wedge {X K : Type} [TopologicalSpace X] [TopologicalSpace K] [SimplyConnectedSpace X] [TauCeti.CWType K] (n : ℕ) {J : Type}
    (hzero : ∀ k : ℕ, 2 ≤ k → k ≠ n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    (e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) ≃ₗ[ℤ] (J →₀ ℤ))
    (i : C(X, K)) (p : C(K, X)) (h : (p.comp i).Homotopic (ContinuousMap.id X)) :
    Nonempty (X ≃ₕ TopCat.sphereWedge.{0} (fun _ : J ↦ n + 2)) := by
  obtain ⟨f, hf⟩ := weak_wedge n hzero e
  have hW : TauCeti.CWType (TopCat.sphereWedge.{0} (fun _ : J ↦ n + 2)) := TopCat.cwType_sphereWedge _
  obtain ⟨q, hq⟩ := hf.exists_comp_homotopic p
  have h1 : (f.comp (q.comp i)).Homotopic (ContinuousMap.id X) := by
    have h2 := hq.comp (ContinuousMap.Homotopic.refl i)
    rw [ContinuousMap.comp_assoc] at h2
    exact h2.trans h
  have h2 : ((q.comp i).comp f).Homotopic (ContinuousMap.id _) := by
    refine hf.homotopic_of_comp_homotopic ?_
    have h3 := h1.comp (ContinuousMap.Homotopic.refl f)
    rw [ContinuousMap.comp_assoc, ContinuousMap.id_comp] at h3
    rw [ContinuousMap.comp_id]
    exact h3
  exact ⟨⟨q.comp i, f, h1, h2⟩⟩

end WLevel
end
end
