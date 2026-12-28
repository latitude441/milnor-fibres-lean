/-
Copyright (c) 2026 Google LLC (DeepMind formal papers, PaperLib). Released under Apache 2.0 license.
Trimmed copy of PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead (github.com/google-deepmind/formal-papers; only the declarations that this repository uses); toolchain v4.36.0-rc1.
-/
module

public import Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.RelativeHurewicz.Theorem
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Whitehead
public import Library.ThirdParty.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Library.ThirdParty.Compat437

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Metric Set Topology

open scoped unitInterval Topology.Homotopy ContinuousMap

universe u

section MappingCylinderCore

private lemma isIso_of_homotopyEquiv {R : Type u} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (k : ℕ) :
    IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map (TopCat.ofHom e.toFun)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (e.bijective_singularHomologyMap R k)

private lemma isZero_mappingCylinder_relHomology_of_epi_of_mono {R : Type u} [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {m : ℕ}
    (hepi : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (m + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)))
    (hmono : Mono (((singularHomologyFunctor.{u} (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f))) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
      (range (MappingCylinder.incl f))).singularHomology (ModuleCat.of R R) (m + 1)) := by
  let RR := ModuleCat.of R R
  let H := fun k ↦ (singularHomologyFunctor.{u} (ModuleCat.{u} R) k).obj RR
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
    (range (MappingCylinder.incl f))
  let ψ := MappingCylinder.inclHomeomorph f
  let ψHom : TopCat.of X ⟶ P.snd := TopCat.ofHom ψ.toContinuousMap
  let projHom : P.fst ⟶ TopCat.of Y := TopCat.ofHom (MappingCylinder.proj f)
  have hψ_iso : ∀ k, IsIso ((H k).map ψHom) :=
    fun k ↦ isIso_of_homotopyEquiv ψ.toHomotopyEquiv k
  have hproj_iso : ∀ k, IsIso ((H k).map projHom) := fun k ↦
    by
      have h := isIso_of_homotopyEquiv (R := R) (MappingCylinder.homotopyEquiv f) k
      rw [MappingCylinder.homotopyEquiv_toFun] at h
      exact h
  have hfac : ∀ k, (H k).map (TopCat.ofHom f) =
      (H k).map ψHom ≫ (H k).map P.map ≫ (H k).map projHom := by
    intro k
    have hcomp : ψHom ≫ P.map ≫ projHom = TopCat.ofHom f := by
      ext x
      exact DFunLike.congr_fun
        (MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph (f := f)) x
    rw [← hcomp, Functor.map_comp, Functor.map_comp]
  have hepi_ι : Epi ((H (m + 1)).map P.map) := by
    have : IsIso ((H (m + 1)).map ψHom) := hψ_iso (m + 1)
    have : IsIso ((H (m + 1)).map projHom) := hproj_iso (m + 1)
    have hEq : (H (m + 1)).map P.map = inv ((H (m + 1)).map ψHom) ≫
        (H (m + 1)).map (TopCat.ofHom f) ≫ inv ((H (m + 1)).map projHom) := by
      simp [hfac]
    rw [hEq]
    infer_instance
  have hmono_ι : Mono ((H m).map P.map) := by
    have : IsIso ((H m).map ψHom) := hψ_iso m
    have : IsIso ((H m).map projHom) := hproj_iso m
    have hEq : (H m).map P.map = inv ((H m).map ψHom) ≫
        (H m).map (TopCat.ofHom f) ≫ inv ((H m).map projHom) := by
      simp [hfac]
    rw [hEq]
    infer_instance
  have hπ_zero : P.singularHomologyπ RR (m + 1) = 0 := by
    have : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) RR (m + 1)) := hepi_ι
    exact (cancel_epi (SSet.homologyMap (TopCat.toSSet.map P.map) RR (m + 1))).1 <|
      (P.homologyMap_comp_singularHomologyπ RR (m + 1)).trans Limits.comp_zero.symm
  have hδ_zero : P.singularHomologyδ RR (m + 1) m rfl = 0 := by
    have : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) RR m) := hmono_ι
    exact (cancel_mono (SSet.homologyMap (TopCat.toSSet.map P.map) RR m)).1 <|
      (P.singularHomologyδ_comp RR (m + 1) m rfl).trans Limits.zero_comp.symm
  have hex := P.singularHomology_exact_relative RR (m + 1) m rfl
  have : Mono (P.singularHomologyδ RR (m + 1) m rfl) := hex.mono_g hπ_zero
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (P.singularHomologyδ RR (m + 1) m rfl)).1
  rw [Category.id_comp, Limits.zero_comp, hδ_zero]

private lemma isNConnected_of_relHomotopyGroup_subsingleton {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {f : C(X, Y)} {n : ℕ}
    (hrel : ∀ k : ℕ, k < n → ∀ b : range (MappingCylinder.incl f),
      Subsingleton (RelHomotopyGroup (Fin k)
        ⟨TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
          (range (MappingCylinder.incl f)), b⟩)) :
    f.IsNConnected n := by
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
    (range (MappingCylinder.incl f))
  let ψ : X ≃ₜ P.snd := MappingCylinder.inclHomeomorph f
  have hM_pc : PathConnectedSpace P.fst :=
    (MappingCylinder.homotopyEquiv f).symm.pathConnectedSpace
  have hA_pc : PathConnectedSpace P.snd :=
    @Homeomorph.pathConnectedSpace X P.snd _ _ ‹PathConnectedSpace X› ψ
  have hι_conn : P.map.hom.IsNConnected n := by
    refine ⟨fun y ↦ ?_, fun k hk (a : P.snd) ↦ ?_, fun k hk (a : P.snd) ↦ ?_⟩
    · obtain ⟨x₀⟩ : Nonempty X := inferInstance
      exact ⟨ψ x₀, @PathConnectedSpace.joined P.fst _ hM_pc (P.map (ψ x₀)) y⟩
    · cases k with
      | zero =>
        have : Subsingleton (π_ 0 P.snd a) :=
          (@pathConnectedSpace_iff_subsingleton_homotopyGroup_zero P.snd _ (Fin 0) _ a).1 hA_pc
        exact fun _ _ _ ↦ Subsingleton.elim _ _
      | succ m =>
        let BP : BasedTopPair.{u} := ⟨P, a⟩
        have hsub : Subsingleton (RelHomotopyGroup (Fin (m + 1)) BP) := hrel (m + 1) hk a
        let φ := HomotopyGroup.mapHom (N := Fin (m + 1)) P.map.hom (rfl : P.map a = P.map a)
        have hker : ∀ g : HomotopyGroup (Fin (m + 1)) P.snd a, φ g = 1 → g = 1 := by
          intro g hg
          have hg' : HomotopyGroup.map (N := Fin (m + 1)) BP.pair.map.hom rfl g =
              ⟦GenLoop.const⟧ := by
            rw [← HomotopyGroup.one_def]
            exact hg
          obtain ⟨r, rfl⟩ := RelHomotopyGroup.mem_range_boundary_iff.2 hg'
          rw [Subsingleton.elim r default, RelHomotopyGroup.boundary_default,
            HomotopyGroup.one_def]
        intro x y hxy
        have hxy' : φ (x * y⁻¹) = 1 := by
          rw [map_mul, map_inv]
          change HomotopyGroup.map P.map.hom rfl x * (HomotopyGroup.map P.map.hom rfl y)⁻¹ = 1
          rw [hxy, mul_inv_cancel]
        exact mul_inv_eq_one.1 (hker _ hxy')
    · cases k with
      | zero =>
        have : Subsingleton (π_ 0 P.fst (P.map a)) :=
          (@pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
            P.fst _ (Fin 0) _ (P.map a)).1 hM_pc
        exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
      | succ m =>
        let BP : BasedTopPair.{u} := ⟨P, a⟩
        have hsub : Subsingleton (RelHomotopyGroup (Fin m) BP) := hrel m (by omega) a
        let e := HomotopyGroup.congrEquiv (X := P.fst) (x := P.map a) (finSuccEquiv m)
        let eA := HomotopyGroup.congrEquiv (X := P.snd) (x := a) (finSuccEquiv m)
        intro z
        have hdef : RelHomotopyGroup.ofHomotopyGroup (X := BP) (e z) = default :=
          Subsingleton.elim _ _
        obtain ⟨w, hw⟩ := RelHomotopyGroup.mem_range_homotopyGroupMap_iff.2 hdef
        refine ⟨eA.symm w, ?_⟩
        have hcomm := HomotopyGroup.map_eq_congrEquiv_symm_comp P.map.hom (rfl : P.map a = P.map a)
          (finSuccEquiv m)
        have h1 := congrFun hcomm (eA.symm w)
        dsimp at h1
        rw [h1]
        change e.symm (HomotopyGroup.map P.map.hom rfl (eA (eA.symm w))) = z
        rw [Equiv.apply_symm_apply, hw, Equiv.symm_apply_apply]
  have hψ_we : ψ.toContinuousMap.IsWeakHomotopyEquivalence :=
    ψ.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hproj_we : (MappingCylinder.proj f).IsWeakHomotopyEquivalence :=
    MappingCylinder.homotopyEquiv_toFun (f := f) ▸
      (MappingCylinder.homotopyEquiv f).isWeakHomotopyEquivalence
  have hι' : (ContinuousMap.subtypeVal (range (MappingCylinder.incl f))).IsNConnected n := hι_conn
  have hcomp1 : ((ContinuousMap.subtypeVal (range (MappingCylinder.incl f))).comp
      (MappingCylinder.inclHomeomorph f).toContinuousMap).IsNConnected n :=
    (hψ_we.isNConnected_comp_iff').2 hι'
  have hcomp2 : ((MappingCylinder.proj f).comp
      ((ContinuousMap.subtypeVal (range (MappingCylinder.incl f))).comp
        (MappingCylinder.inclHomeomorph f).toContinuousMap)).IsNConnected n :=
    (hproj_we.isNConnected_comp_iff).2 hcomp1
  rwa [MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph] at hcomp2

private lemma isNConnected_of_singularHomology_ring (R : Type u) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    {f : C(X, Y)} {n : ℕ} (hn : 2 ≤ n)
    (hiso : ∀ k < n, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)))
    (hepi : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)))
    (hHurewicz : ∀ (A : Set (TopCat.of (MappingCylinder f))) [SimplyConnectedSpace A]
      (b : A) (m : ℕ),
      (∀ z : TopCat.of (MappingCylinder f), ∃ a ∈ A, Joined z a) →
      (∀ j < m + 1, Subsingleton (RelHomotopyGroup (Fin j) ⟨TopPair.ofSubset A, b⟩)) →
      Additive (RelHomotopyGroup (Fin (m + 1)) ⟨TopPair.ofSubset A, b⟩) ≃+
        ↑((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) (m + 2) : ModuleCat.{u} R)) :
    f.IsNConnected n := by
  let RR := ModuleCat.of R R
  let A : Set (TopCat.of (MappingCylinder f)) := range (MappingCylinder.incl f)
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f)) A
  let ψ := MappingCylinder.inclHomeomorph f
  have hA_sc : SimplyConnectedSpace A := ψ.symm.toHomotopyEquiv.simplyConnectedSpace
  have hM_sc : SimplyConnectedSpace (MappingCylinder f) :=
    (MappingCylinder.homotopyEquiv f).simplyConnectedSpace
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let b₀ : A := ψ x₀
  have hjoined : ∀ y : Y, ∃ x : X, Joined (f x) y :=
    fun y ↦ ⟨x₀, PathConnectedSpace.joined (f x₀) y⟩
  have hjoinedM : ∀ m : TopCat.of (MappingCylinder f), ∃ a ∈ A, Joined m a :=
    MappingCylinder.exists_mem_range_incl_joined hjoined
  have hHrel : ∀ m : ℕ, m + 1 ≤ n → IsZero (P.singularHomology RR (m + 1)) := by
    intro m hm
    have hepi_m : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (m + 1)).obj RR).map
        (TopCat.ofHom f)) := by
      rcases hm.eq_or_lt with rfl | hlt
      · exact hepi
      · have := hiso (m + 1) hlt
        infer_instance
    have hmono_m : Mono (((singularHomologyFunctor.{u} (ModuleCat.{u} R) m).obj RR).map
        (TopCat.ofHom f)) := by
      have := hiso m (by omega)
      infer_instance
    exact isZero_mappingCylinder_relHomology_of_epi_of_mono hepi_m hmono_m
  have hrel : ∀ k : ℕ, k < n → ∀ b : A,
      Subsingleton (RelHomotopyGroup (Fin k) ⟨P, b⟩) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro b
      suffices Subsingleton (RelHomotopyGroup (Fin k) ⟨P, b₀⟩) from
        (RelHomotopyGroup.subsingleton_iff_of_joined (X := ⟨P, b₀⟩)
          (PathConnectedSpace.joined b₀ b)).1 this
      cases k with
      | zero =>
        have hA0 : Subsingleton (HomotopyGroup (Fin 0) P.snd b₀) :=
          (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b₀).1 inferInstance
        have hM1 : Subsingleton (HomotopyGroup (Option (Fin 0)) P.fst (P.map b₀)) := by
          have hfg : Subsingleton (FundamentalGroup (MappingCylinder f) (P.map b₀)) :=
            HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.1 (TauCeti.subsingleton_homotopyGroup_of_lt_two (X := MappingCylinder f) (P.map b₀) one_lt_two)
          exact (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton_congr.2
            hfg
        exact RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup hA0 hM1
      | succ m =>
        have hsubH : Subsingleton ↑(P.singularHomology RR (m + 2) : ModuleCat.{u} R) :=
          @ModuleCat.subsingleton_of_isZero R _ (P.singularHomology RR (m + 2))
            (hHrel (m + 1) (by omega))
        have heq := hHurewicz A b₀ m hjoinedM (fun j hj ↦ ih j (by omega) (by omega) b₀)
        exact (Additive.ofMul.trans heq.toEquiv).subsingleton_congr.2 hsubH
  exact isNConnected_of_relHomotopyGroup_subsingleton (f := f) hrel

lemma isIso_singularHomology_zero_of_pathConnected {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C) (f : C(X, Y)) :
    IsIso (((singularHomologyFunctor.{u} C 0).obj R).map (TopCat.ofHom f)) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let sX := TauCeti.singularHomology₀Section R (X := TopCat.of X) x₀
  let εX := (TopCat.of X).singularHomology₀ε R
  let sY := TauCeti.singularHomology₀Section R (X := TopCat.of Y) (f x₀)
  let εY := (TopCat.of Y).singularHomology₀ε R
  have hsX : IsIso sX := ⟨εX,
    TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of X) x₀,
    TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of X) x₀⟩
  have hsY : IsIso sY := ⟨εY,
    TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of Y) (f x₀),
    TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of Y) (f x₀)⟩
  have hnat : sX ≫ ((singularHomologyFunctor.{u} C 0).obj R).map (TopCat.ofHom f) = sY :=
    TauCeti.singularHomology₀Section_naturality R (TopCat.ofHom f) x₀
  have : ((singularHomologyFunctor.{u} C 0).obj R).map (TopCat.ofHom f) = inv sX ≫ sY := by
    rw [← hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [this]
  infer_instance

private lemma isZero_singularHomology_one_of_simplyConnected (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [SimplyConnectedSpace X] :
    IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hsub : ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) (TopCat.of X) x₀) := by
    intro k hk
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).1 inferInstance
    · have hfg : Subsingleton (FundamentalGroup X x₀) :=
        HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.1 (TauCeti.subsingleton_homotopyGroup_of_lt_two x₀ one_lt_two)
      exact (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.2 hfg
  exact TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
    (X := TopCat.of X) hsub R (by decide) (by decide)

private lemma isIso_singularHomology_one_of_simplyConnected (R : Type u) [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y)) :
    IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)) := by
  have hX := isZero_singularHomology_one_of_simplyConnected R (X := X)
  have hY := isZero_singularHomology_one_of_simplyConnected R (X := Y)
  exact ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

end MappingCylinderCore

namespace ContinuousMap

section HomologicalWhitehead

/-- **Homological Whitehead theorem** for simply connected CW types: a map that is bijective on integral homology in the degrees `≥ 2` is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_of_singularHomologyMap_int {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] [CWType X] [CWType Y] (f : C(X, Y)) (hbij : ∀ k ≥ 2, Function.Bijective (f.singularHomologyMap ℤ k)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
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
  exact ⟨hwe.homotopyEquiv, hwe.homotopyEquiv_toFun⟩

end HomologicalWhitehead

end ContinuousMap

end
