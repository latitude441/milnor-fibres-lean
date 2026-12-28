/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Compat437
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Disk
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Exact
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import Library.ThirdParty.Topology.Homotopy.MappingCylinder
public import Library.ThirdParty.Topology.CWComplex.Classical.CWType
public import Library.ThirdParty.Topology.CWComplex.Classical.Cylinder

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Homotopy/Whitehead.lean). -/

public section

universe w

open Set Topology Topology.RelCWComplex

open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {f : C(X, Y)}

/-- The relative homotopy groups `π_{k+1}(M_f, X, x)` of the mapping cylinder of an `n`-connected
map `f : X → Y`, relative to its bottom face `X`, are trivial for `k < n` at every basepoint of the
bottom face. Here `k` is the number of cube directions `N`. -/
theorem IsNConnected.subsingleton_relHomotopyGroup_mappingCylinder {n : ℕ}
    (hf : f.IsNConnected n) (N : Type w) [Finite N] (hN : Nat.card N < n)
    (b : range (TauCeti.MappingCylinder.incl f)) :
    Subsingleton (TauCeti.RelHomotopyGroup N
      ⟨TopPair.ofSubset (X := TopCat.of (TauCeti.MappingCylinder f))
        (range (TauCeti.MappingCylinder.incl f)), b⟩) := by
  open TauCeti.MappingCylinder in
  let ψ := inclHomeomorph f
  let ι := ContinuousMap.subtypeVal (range (incl f))
  have hιψ : (ι.comp ψ.toContinuousMap).IsNConnected n :=
    (homotopyEquiv_toFun (f := f) ▸
      (homotopyEquiv f).isWeakHomotopyEquivalence).isNConnected_comp_iff.1
        (by rwa [proj_comp_subtypeVal_comp_inclHomeomorph])
  have hι : ι.IsNConnected n := by
    have h : (ι.comp ψ.toContinuousMap).comp ψ.symm.toContinuousMap = ι := by
      ext m
      exact congrArg ι (ψ.apply_symm_apply m)
    rw [← h]
    exact (ψ.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff').2 hιψ
  exact TauCeti.RelHomotopyGroup.subsingleton_of_injective_of_surjective
    (hι.map_injective N hN b) (hι.map_surjective (Option N) (by rw [Finite.card_option]; lia) b)

/-- The relative homotopy groups `π_{n+1}(M_f, X, x)` of the mapping cylinder of a weak homotopy
equivalence `f : X → Y`, relative to its bottom face `X`, are trivial at every basepoint of the
bottom face. -/
theorem IsWeakHomotopyEquivalence.subsingleton_relHomotopyGroup_mappingCylinder
    (hf : f.IsWeakHomotopyEquivalence) (N : Type w) [Finite N]
    (b : range (TauCeti.MappingCylinder.incl f)) :
    Subsingleton (TauCeti.RelHomotopyGroup N
      ⟨TopPair.ofSubset (X := TopCat.of (TauCeti.MappingCylinder f))
        (range (TauCeti.MappingCylinder.incl f)), b⟩) :=
  (hf.isNConnected (Nat.card N + 1)).subsingleton_relHomotopyGroup_mappingCylinder N
    (Nat.lt_add_one _) b

end ContinuousMap

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {f : C(X, Y)}

variable {X' : Type*} [TopologicalSpace X'] [T2Space X'] {C : Set X'} [CWComplex C]

/-- **Maps out of a CW complex lift through a weak homotopy equivalence up to homotopy**
(the surjectivity half of Hatcher, Proposition 4.22). If `f : X → Y` is a weak homotopy
equivalence and `C` is a CW complex, then every map `g : C → Y` is homotopic to `f ∘ g'` for some
`g' : C → X`. -/
private theorem exists_comp_homotopic_cwComplex (hf : f.IsWeakHomotopyEquivalence) (g : C(C, Y)) :
    ∃ g' : C(C, X), (f.comp g').Homotopic g := by
  open TauCeti TauCeti.MappingCylinder in
  obtain ⟨g₁, hg₁, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C) (D := ∅) (Y := TopCat.of (MappingCylinder f)) (B := range (incl f))
    (fun _ ↦ exists_mem_range_incl_joined hf.exists_joined)
    (fun _ _ b ↦ hf.subsingleton_relHomotopyGroup_mappingCylinder _ b) ((mkBase f).comp g)
    (fun _ hx ↦ absurd hx (notMem_empty _))
  let ψ := inclHomeomorph f
  let g' : C(C, X) := ψ.symm.toContinuousMap.comp
    ⟨fun c ↦ (⟨g₁ c, hrange (mem_range_self c)⟩ : range (incl f)), g₁.continuous.subtype_mk _⟩
  have hg' : (incl f).comp g' = g₁ := by
    ext c
    rw [ContinuousMap.comp_apply, ← inclHomeomorph_apply_coe]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨g₁ c, hrange (mem_range_self c)⟩)
  refine ⟨g', ?_⟩
  have h := (ContinuousMap.Homotopic.refl (proj f)).comp hg₁.homotopic.symm
  rwa [← comp_assoc, proj_comp_mkBase, id_comp, ← hg', ← comp_assoc, proj_comp_incl] at h

/-- Maps out of a CW complex that become homotopic after composition with a weak homotopy
equivalence are homotopic (the injectivity half of Hatcher, Proposition 4.22, for a CW complex). -/
private theorem homotopic_of_comp_homotopic_cwComplex (hf : f.IsWeakHomotopyEquivalence)
    {g₀ g₁ : C(C, X)} (h : (f.comp g₀).Homotopic (f.comp g₁)) : g₀.Homotopic g₁ := by
  open TauCeti TauCeti.MappingCylinder in
  have hM : ((incl f).comp g₀).Homotopic ((incl f).comp g₁) := by
    have h₀ := (incl_homotopic_mkBase_comp (f := f)).comp (ContinuousMap.Homotopic.refl g₀)
    have h₁ := (incl_homotopic_mkBase_comp (f := f)).comp (ContinuousMap.Homotopic.refl g₁)
    rw [comp_assoc] at h₀ h₁
    exact h₀.trans (((ContinuousMap.Homotopic.refl (mkBase f)).comp h).trans h₁.symm)
  obtain ⟨F⟩ := hM
  let _ := relCWComplexCylinder C (∅ : Set X')
  let Φ : C(↥(C ×ˢ (univ : Set I)), TopCat.of (MappingCylinder f)) :=
    ⟨fun p ↦ F (p.val.2, ⟨p.val.1, p.property.1⟩), by fun_prop⟩
  have hΦ : MapsTo Φ {p | (p : X' × I) ∈ C ×ˢ {0, 1} ∪ ∅ ×ˢ univ} (range (incl f)) := by
    rintro ⟨⟨x, t⟩, hx, -⟩ (⟨-, (rfl | rfl)⟩ | ⟨⟨⟩, -⟩)
    · exact ⟨g₀ ⟨x, hx⟩, (F.apply_zero _).symm⟩
    · exact ⟨g₁ ⟨x, hx⟩, (F.apply_one _).symm⟩
  obtain ⟨Φ', ⟨H⟩, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C ×ˢ (univ : Set I)) (D := C ×ˢ {0, 1} ∪ ∅ ×ˢ univ)
    (Y := TopCat.of (MappingCylinder f)) (B := range (incl f)) (fun h ↦ isEmptyElim h.some)
    (fun _ _ b ↦ hf.subsingleton_relHomotopyGroup_mappingCylinder _ b) Φ hΦ
  let ψ := inclHomeomorph f
  let κ : C(I × C, ↥(C ×ˢ (univ : Set I))) :=
    ⟨fun q ↦ ⟨(q.2, q.1), q.2.property, mem_univ _⟩, by fun_prop⟩
  have hend (c : C) (t : I) (ht : t ∈ ({0, 1} : Set I)) : Φ' (κ (t, c)) = F (t, c) :=
    (H.fst_eq_snd (Or.inl ⟨c.property, ht⟩)).symm
  refine ⟨⟨ψ.symm.toContinuousMap.comp
    ((⟨fun p ↦ ⟨Φ' p, hrange (mem_range_self p)⟩, Φ'.continuous.subtype_mk _⟩ :
      C(↥(C ×ˢ (univ : Set I)), range (incl f))).comp κ), fun c ↦ ?_, fun c ↦ ?_⟩⟩
  · refine ψ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hend c 0 (Or.inl rfl)).trans ((F.apply_zero c).trans (inclHomeomorph_apply_coe _).symm)
  · refine ψ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hend c 1 (Or.inr rfl)).trans ((F.apply_one c).trans (inclHomeomorph_apply_coe _).symm)

variable {K : Type*} [TopologicalSpace K] [hK : TauCeti.CWType K]

/-- Maps out of a space of CW type lift through a weak homotopy equivalence up to homotopy
(the surjectivity half of Hatcher, Proposition 4.22). -/
theorem exists_comp_homotopic (hf : f.IsWeakHomotopyEquivalence) (g : C(K, Y)) :
    ∃ g' : C(K, X), (f.comp g').Homotopic g := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := hK.exists_homotopyEquiv
  obtain ⟨g', hg'⟩ := hf.exists_comp_homotopic_cwComplex (g.comp e.invFun)
  refine ⟨g'.comp e.toFun, ?_⟩
  have h := hg'.comp (ContinuousMap.Homotopic.refl e.toFun)
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc] at h
  exact h.trans (by simpa only [ContinuousMap.comp_id] using
    (ContinuousMap.Homotopic.refl g).comp e.left_inv)

/-- **Lifts through a weak homotopy equivalence are unique up to homotopy** (the injectivity half
of Hatcher, Proposition 4.22). If `f : X → Y` is a weak homotopy equivalence and `K` has CW type,
then two maps `g₀, g₁ : K → X` are homotopic as soon as `f ∘ g₀` and `f ∘ g₁` are. -/
theorem homotopic_of_comp_homotopic (hf : f.IsWeakHomotopyEquivalence) {g₀ g₁ : C(K, X)}
    (h : (f.comp g₀).Homotopic (f.comp g₁)) : g₀.Homotopic g₁ := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := hK.exists_homotopyEquiv
  have he := h.comp (ContinuousMap.Homotopic.refl e.invFun)
  rw [comp_assoc, comp_assoc] at he
  have hC := hf.homotopic_of_comp_homotopic_cwComplex he
  have h₀ := (ContinuousMap.Homotopic.refl g₀).comp e.left_inv
  have h₁ := (ContinuousMap.Homotopic.refl g₁).comp e.left_inv
  rw [comp_id, ← comp_assoc] at h₀ h₁
  exact h₀.symm.trans ((hC.comp (ContinuousMap.Homotopic.refl e.toFun)).trans h₁)

/-- **Composition with a weak homotopy equivalence is injective on homotopy classes** of maps
out of a space of CW type (Hatcher, Proposition 4.22): `f ∘ g₀ ≃ f ∘ g₁` exactly when
`g₀ ≃ g₁`. Surjectivity is `ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic`. -/
@[simp]
theorem comp_homotopic_comp_iff (hf : f.IsWeakHomotopyEquivalence) {g₀ g₁ : C(K, X)} :
    (f.comp g₀).Homotopic (f.comp g₁) ↔ g₀.Homotopic g₁ :=
  ⟨hf.homotopic_of_comp_homotopic, (ContinuousMap.Homotopic.refl f).comp⟩

variable [TauCeti.CWType X] [TauCeti.CWType Y]

/-- **Whitehead's theorem** (Hatcher, Theorem 4.5). A weak homotopy equivalence `f` between spaces
of CW type is a homotopy equivalence. This is the homotopy equivalence whose forward map is `f`
itself (`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun`); its homotopy inverse is a
lift of the identity through `f` given by
`ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic`. -/
noncomputable def homotopyEquiv (hf : f.IsWeakHomotopyEquivalence) : X ≃ₕ Y :=
  have hfg := (hf.exists_comp_homotopic (ContinuousMap.id Y)).choose_spec
  { toFun := f
    invFun := (hf.exists_comp_homotopic (ContinuousMap.id Y)).choose
    left_inv := by
      set g := (hf.exists_comp_homotopic (ContinuousMap.id Y)).choose
      obtain ⟨h, hgh⟩ := (hf.of_postcomp (IsWeakHomotopyEquivalence.id.of_homotopic hfg.symm))
        |>.exists_comp_homotopic (ContinuousMap.id X)
      have hfh : f.Homotopic h := by
        have := (ContinuousMap.Homotopic.refl f).comp hgh.symm
        have hfgh := hfg.comp (ContinuousMap.Homotopic.refl h)
        rw [comp_id, ← comp_assoc] at this
        rw [id_comp] at hfgh
        exact this.trans hfgh
      exact ((ContinuousMap.Homotopic.refl g).comp hfh).trans hgh
    right_inv := hfg }

@[simp]
theorem homotopyEquiv_toFun (hf : f.IsWeakHomotopyEquivalence) : hf.homotopyEquiv.toFun = f :=
  (rfl)

end ContinuousMap.IsWeakHomotopyEquivalence

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {A A' B D X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TauCeti.CWType A]

/-- The map `A → B` induced by `φ : X → Y` between spaces over `X` and `Y`: given `a : A → X` with
`A` of CW type and a weak homotopy equivalence `b : B → Y`, a lift of `φ ∘ a` through `b`, so that
the square of `φ` and the lift with `a` and `b` commutes up to homotopy
(`ContinuousMap.IsWeakHomotopyEquivalence.comp_lift_homotopic`). It is determined up to homotopy
by this property (`ContinuousMap.IsWeakHomotopyEquivalence.homotopic_lift`). -/
noncomputable def lift {b : C(B, Y)} (hb : b.IsWeakHomotopyEquivalence) (a : C(A, X))
    (φ : C(X, Y)) : C(A, B) :=
  (hb.exists_comp_homotopic (φ.comp a)).choose

/-- The square of `φ` and its lift commutes up to homotopy: `b ∘ lift ≃ φ ∘ a`. -/
theorem comp_lift_homotopic {b : C(B, Y)} (hb : b.IsWeakHomotopyEquivalence) (a : C(A, X))
    (φ : C(X, Y)) : (b.comp (hb.lift a φ)).Homotopic (φ.comp a) :=
  (hb.exists_comp_homotopic (φ.comp a)).choose_spec

/-- **The lift of `φ` is a weak homotopy equivalence exactly when `φ` is**, when `a` is also a
weak homotopy equivalence. -/
@[simp]
theorem isWeakHomotopyEquivalence_lift_iff {a : C(A, X)} {b : C(B, Y)}
    (ha : a.IsWeakHomotopyEquivalence) (hb : b.IsWeakHomotopyEquivalence) {φ : C(X, Y)} :
    (hb.lift a φ).IsWeakHomotopyEquivalence ↔ φ.IsWeakHomotopyEquivalence := by
  have h := hb.comp_lift_homotopic a φ
  refine ⟨fun hψ ↦ ha.of_precomp ((hb.comp hψ).of_homotopic h), fun hφ ↦ ?_⟩
  exact hb.of_postcomp ((hφ.comp ha).of_homotopic h.symm)

end ContinuousMap.IsWeakHomotopyEquivalence
