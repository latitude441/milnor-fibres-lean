/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Library.ThirdParty.Algebra.Homology.Boundaries
public import Library.ThirdParty.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/Split.lean). -/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

section HasZeroMorphisms

variable [HasZeroMorphisms C] (K : HomologicalComplex C c)

/-- The projection from the cycles onto a projective homology object is a split epimorphism.
This only requires homology in degree `i`, in a category with zero morphisms. -/
instance isSplitEpi_homologyπ_of_projective (i : ι) [K.HasHomology i]
    [Projective (K.homology i)] : IsSplitEpi (K.homologyπ i) :=
  ⟨⟨Projective.factorThru (𝟙 _) (K.homologyπ i), Projective.factorThru_comp _ _⟩⟩

/-- The cycles of a projective term are projective when they split off the term. -/
lemma projective_cycles_of_isSplitMono (i : ι) [K.HasHomology i] [Projective (K.X i)]
    [IsSplitMono (K.iCycles i)] : Projective (K.cycles i) :=
  Retract.projective ⟨K.iCycles i, retraction _, IsSplitMono.id _⟩

variable [∀ i, K.HasHomology i]

/-- The complex with the homology objects of `K` as terms and zero differentials. -/
abbrev homologyComplex : HomologicalComplex C c :=
  graded c fun i ↦ K.homology i

variable [∀ i, IsSplitMono (K.iCycles i)]

/-- The differential into `Kᵢ` followed by the retraction `r : Kᵢ ⟶ Zᵢ` is the corestriction of
the differential to the cycles. -/
@[reassoc]
private lemma d_retraction (j i : ι) : K.d j i ≫ retraction (K.iCycles i) = K.toCycles j i := by
  simp [← K.toCycles_i_assoc]

attribute [local simp] d_retraction d_retraction_assoc

/-- The projection `r ≫ π : Kᵢ ⟶ Hᵢ` onto the complex of homology objects, where `r` is the
chosen retraction of the inclusion of the cycles; it is a chain map since boundaries have zero
homology class.  It depends on the choice of `r`, so it need not be natural in `K`. -/
def toHomologyComplex : K ⟶ K.homologyComplex where
  f i := retraction (K.iCycles i) ≫ K.homologyπ i
  comm' i j _ := by simp [homologyComplex]

/-- The components of the projection onto the complex of homology objects. -/
@[simp]
lemma toHomologyComplex_f (i : ι) :
    K.toHomologyComplex.f i = retraction (K.iCycles i) ≫ K.homologyπ i :=
  (rfl)

/-- On the cycles, the projection onto the complex of homology objects is the projection onto
homology. -/
@[reassoc]
lemma iCycles_toHomologyComplex_f (i : ι) :
    K.iCycles i ≫ K.toHomologyComplex.f i = K.homologyπ i :=
  IsSplitMono.id_assoc _ _

/-- The projection onto the complex of homology objects induces isomorphisms on homology. -/
instance isIso_homologyMap_toHomologyComplex (i : ι) :
    IsIso (homologyMap K.toHomologyComplex i) := by
  have := K.homologyComplex.isIso_iCycles i (c.next i) rfl (by simp)
  have := K.homologyComplex.isIso_homologyπ (c.prev i) i rfl (by simp)
  have h : homologyMap K.toHomologyComplex i ≫ inv (K.homologyComplex.homologyπ i) ≫
      K.homologyComplex.iCycles i = 𝟙 (K.homology i) := by
    refine (cancel_epi (K.homologyπ i)).1 ?_
    rw [homologyπ_naturality_assoc, IsIso.hom_inv_id_assoc, cyclesMap_i]
    exact (iCycles_toHomologyComplex_f K i).trans (Category.comp_id _).symm
  have : IsIso (homologyMap K.toHomologyComplex i ≫ inv (K.homologyComplex.homologyπ i) ≫
      K.homologyComplex.iCycles i) := by
    rw [h]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ (inv (K.homologyComplex.homologyπ i) ≫
    K.homologyComplex.iCycles i)

namespace Split

variable [∀ i, IsSplitEpi (K.homologyπ i)]

/-- The inclusion `s ≫ ι : Hᵢ ⟶ Kᵢ`, a chain map since it lands in the cycles. -/
private def incl : K.homologyComplex ⟶ K where
  f i := (section_ (K.homologyπ i) : K.homology i ⟶ _) ≫ K.iCycles i
  comm' i j _ := by simp [homologyComplex]

private lemma incl_toHomologyComplex : incl K ≫ K.toHomologyComplex = 𝟙 _ := by
  ext i
  exact (Category.assoc _ _ _).trans
    ((section_ (K.homologyπ i) ≫= K.iCycles_toHomologyComplex_f i).trans
      (IsSplitEpi.id (K.homologyπ i)))

private lemma toHomologyComplex_f_incl_f (i : ι) :
    K.toHomologyComplex.f i ≫ (incl K).f i =
      retraction (K.iCycles i) ≫ K.homologyπ i ≫ section_ (K.homologyπ i) ≫ K.iCycles i :=
  Category.assoc _ _ _

end Split

end HasZeroMorphisms

/-- The inclusion of the cycles is a split monomorphism when the quotient of the term by its cycles
is projective. This only requires homology in degree `i` and the displayed cokernel in a
preadditive category. -/
instance isSplitMono_iCycles_of_projective [Preadditive C]
    (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] [HasCokernel (K.iCycles i)]
    [Projective (cokernel (K.iCycles i))] : IsSplitMono (K.iCycles i) := by
  let π := cokernel.π (K.iCycles i)
  let s := Projective.factorThru (𝟙 _) π
  have hs : s ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  let δ := cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)
  have hδ : π ≫ δ = K.d i (c.next i) := cokernel.π_desc _ _ _
  let r := K.liftCycles (𝟙 _ - π ≫ s) (c.next i) rfl (by
    simp [Preadditive.sub_comp, ← hδ, Category.assoc, reassoc_of% hs])
  refine .mk' ⟨r, ?_⟩
  rw [← cancel_mono (K.iCycles i), Category.assoc, K.liftCycles_i]
  simp [Preadditive.comp_sub, π]

/-- The boundaries `Bᵢ = ker (Zᵢ ⟶ Hᵢ)` are projective when the cycles `Zᵢ` and the homology `Hᵢ`
are: the projection of the cycles onto projective homology splits, so the boundaries are a retract
of the cycles. This only requires homology in degree `i` and the displayed kernel in a
preadditive category. -/
lemma projective_kernel_homologyπ [Preadditive C] (K : HomologicalComplex C c) (i : ι)
    [K.HasHomology i] [HasKernel (K.homologyπ i)] [Projective (K.cycles i)]
    [Projective (K.homology i)] : Projective (kernel (K.homologyπ i)) :=
  let b := binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel (K.homologyπ i))
  Retract.projective (Y := K.cycles i) ⟨b.inl, b.fst, b.inl_fst⟩

section Abelian

variable [Abelian C] (K : HomologicalComplex C c)

/-- The differential embeds the quotient of a term by its cycles into the next term. -/
instance mono_cokernelDesc_iCycles (i : ι) :
    Mono (cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)) :=
  (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _))
    (K.cyclesIsKernel i (c.next i) rfl)).mono_cokernelDesc

/-- For a relation `i → j` of the shape, the inclusion of the cycles `Zᵢ ⟶ Kᵢ` is a split
monomorphism when the boundaries `Bⱼ = ker (Zⱼ ⟶ Hⱼ)` are projective, since the differential
corestricts to a cokernel `Kᵢ ⟶ Bⱼ` of that inclusion. -/
lemma isSplitMono_iCycles_of_projective_kernel_homologyπ {i j : ι} (hij : c.Rel i j)
    [Projective (kernel (K.homologyπ j))] : IsSplitMono (K.iCycles i) :=
  have := K.epi_toBoundaries hij
  have hS : (ShortComplex.mk _ _ (K.iCycles_toBoundaries i j)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (K.toBoundariesIsCokernel hij) }
  .mk' ⟨hS.splittingOfProjective.r, hS.splittingOfProjective.f_r⟩

variable [∀ i, IsSplitMono (K.iCycles i)]

attribute [local simp] d_retraction d_retraction_assoc

namespace Split

/-- For a relation `j → i` of the shape, the map `Bᵢ ⟶ Kⱼ` through which the projection
`𝟙 - r ≫ ι` of `Kⱼ` onto the complement of the cycles factors. -/
private def fromBoundaries {j i : ι} (hji : c.Rel j i) : kernel (K.homologyπ i) ⟶ K.X j :=
  (CokernelCofork.IsColimit.desc' (K.toBoundariesIsCokernel hji)
    (𝟙 _ - retraction (K.iCycles j) ≫ K.iCycles j) (by simp [Preadditive.comp_sub])).1

private lemma toBoundaries_fromBoundaries {j i : ι} (hji : c.Rel j i) :
    K.toBoundaries j i ≫ fromBoundaries K hji = 𝟙 _ - retraction (K.iCycles j) ≫ K.iCycles j :=
  (CokernelCofork.IsColimit.desc' (K.toBoundariesIsCokernel hji) _ _).2

/-- The map `Bᵢ ⟶ Kⱼ` is a section of the differential: followed by the differential it is the
inclusion of the boundaries. -/
private lemma fromBoundaries_d {j i : ι} (hji : c.Rel j i) :
    fromBoundaries K hji ≫ K.d j i = kernel.ι _ ≫ K.iCycles i := by
  have := K.epi_toBoundaries hji
  rw [← cancel_epi (K.toBoundaries j i), reassoc_of% toBoundaries_fromBoundaries K hji]
  simp [Preadditive.sub_comp]

variable [∀ i, IsSplitEpi (K.homologyπ i)]

/-- The component `r ≫ (𝟙 - π ≫ s) : Kᵢ ⟶ Bᵢ` of `Kᵢ` in the boundaries. -/
private def boundaryPart (i : ι) : K.X i ⟶ kernel (K.homologyπ i) :=
  kernel.lift _ (retraction (K.iCycles i) ≫ (𝟙 _ - K.homologyπ i ≫ section_ (K.homologyπ i)))
    (by simp [Preadditive.sub_comp])

/-- The differential into `Kᵢ`, followed by the boundary component, is the corestriction of the
differential to the boundaries. -/
private lemma d_boundaryPart (j i : ι) : K.d j i ≫ boundaryPart K i = K.toBoundaries j i := by
  rw [← cancel_mono (kernel.ι _)]
  simp [boundaryPart, Preadditive.comp_sub]

/-- The homotopy `Kᵢ ⟶ Kⱼ` for a relation `j → i` of the shape. -/
private def htpy (i j : ι) (hji : c.Rel j i) : K.X i ⟶ K.X j :=
  boundaryPart K i ≫ fromBoundaries K hji

/-- `h ≫ d` is the boundary component `r ≫ (𝟙 - π ≫ s) ≫ ι` of `Kᵢ`. -/
private lemma htpy_d {i j : ι} (hji : c.Rel j i) :
    htpy K i j hji ≫ K.d j i =
      retraction (K.iCycles i) ≫ (𝟙 _ - K.homologyπ i ≫ section_ (K.homologyπ i)) ≫
        K.iCycles i := by
  simp [htpy, fromBoundaries_d, boundaryPart]

/-- `d ≫ h` is the projection `𝟙 - r ≫ ι` onto the complement of the cycles. -/
private lemma d_htpy {i k : ι} (hik : c.Rel i k) :
    K.d i k ≫ htpy K k i hik = 𝟙 _ - retraction (K.iCycles i) ≫ K.iCycles i := by
  rw [htpy, reassoc_of% d_boundaryPart K i k, toBoundaries_fromBoundaries]

/-- The identity of `K` minus the idempotent `toHomologyComplex ≫ incl` is `d h + h d`.  The term
`d h` is the component of `Kᵢ` in the complement of the cycles, which vanishes when no differential
leaves `i`, and `h d` is the component in the boundaries, which vanishes when no differential
arrives. -/
private lemma id_sub_toHomologyComplex_incl :
    𝟙 K - K.toHomologyComplex ≫ incl K = Homotopy.nullHomotopicMap' (htpy K) := by
  ext i
  have hZ (hn : ∀ l, ¬c.Rel i l) : retraction (K.iCycles i) ≫ K.iCycles i = 𝟙 _ := by
    have := K.isIso_iCycles i (c.next i) rfl (K.shape _ _ (hn _))
    rw [IsIso.eq_inv_of_hom_inv_id (IsSplitMono.id (K.iCycles i)), IsIso.inv_hom_id]
  have hB (hp : ∀ l, ¬c.Rel l i) : K.homologyπ i ≫ section_ (K.homologyπ i) = 𝟙 _ := by
    have := K.isIso_homologyπ (c.prev i) i rfl (K.shape _ _ (hp _))
    rw [IsIso.eq_inv_of_inv_hom_id (IsSplitEpi.id (K.homologyπ i)), IsIso.hom_inv_id]
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, HomologicalComplex.comp_f,
    toHomologyComplex_f_incl_f]
  by_cases hn : c.Rel i (c.next i) <;> by_cases hp : c.Rel (c.prev i) i
  · rw [Homotopy.nullHomotopicMap'_f hp hn, d_htpy, htpy_d]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc]
    abel
  · have hp' : ∀ l, ¬c.Rel l i := fun l hl ↦ hp (by rwa [c.prev_eq' hl])
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right hn hp', d_htpy, reassoc_of% hB hp']
  · have hn' : ∀ l, ¬c.Rel i l := fun l hl ↦ hn (by rwa [c.next_eq' hl])
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left hp hn', htpy_d, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, hZ hn', Category.assoc]
  · have hp' : ∀ l, ¬c.Rel l i := fun l hl ↦ hp (by rwa [c.prev_eq' hl])
    have hn' : ∀ l, ¬c.Rel i l := fun l hl ↦ hn (by rwa [c.next_eq' hl])
    rw [Homotopy.nullHomotopicMap'_f_eq_zero hn' hp', reassoc_of% hB hp', hZ hn', sub_self]

/-- The homotopy equivalence between `K` and the complex of its homology objects with zero
differentials. -/
private def homotopyEquiv : HomotopyEquiv K K.homologyComplex where
  hom := K.toHomologyComplex
  inv := incl K
  homotopyHomInvId :=
    (Homotopy.equivSubZero.symm
      ((Homotopy.ofEq (id_sub_toHomologyComplex_incl K)).trans
        (Homotopy.nullHomotopy' (htpy K)))).symm
  homotopyInvHomId := Homotopy.ofEq (incl_toHomologyComplex K)

end Split

variable [∀ i, IsSplitEpi (K.homologyπ i)]

end Abelian

end HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℕ) [∀ n, Projective (K.X n)]

/-- In a chain complex indexed by `ℕ` with projective terms, the cycles in degree `n` are
projective when the homology objects below degree `n` are projective. -/
theorem projective_cycles_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (K.homology j)) : Projective (K.cycles n) := by
  induction n with
  | zero =>
    exact Projective.of_iso K.cycles₀Iso.symm inferInstance
  | succ n ih =>
    have := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    have := K.projective_kernel_homologyπ n
    have := K.isSplitMono_iCycles_of_projective_kernel_homologyπ (i := n + 1) (j := n) rfl
    exact K.projective_cycles_of_isSplitMono (n + 1)

/-- In a chain complex indexed by `ℕ` with projective terms, the cycles in degree `n` split off
the term when the homology objects below degree `n` are projective. -/
theorem isSplitMono_iCycles_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (K.homology j)) : IsSplitMono (K.iCycles n) := by
  cases n with
  | zero => exact IsSplitMono.of_iso _
  | succ n =>
    have := K.projective_cycles_of_projective_homology_lt n fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    have := K.projective_kernel_homologyπ n
    exact K.isSplitMono_iCycles_of_projective_kernel_homologyπ (j := n) rfl

variable [∀ n, Projective (K.homology n)]

end ChainComplex

namespace HomologicalComplex

section QuasiIso

open Split

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} [∀ i, IsSplitMono (K.iCycles i)]
  [∀ i, IsSplitEpi (K.homologyπ i)] [∀ i, IsSplitMono (L.iCycles i)]
  [∀ i, IsSplitEpi (L.homologyπ i)] (f : K ⟶ L)

/-- The map `G = e_K⁻¹ ≫ f ≫ e_L` between the complexes of homology objects, through the homotopy
equivalences `e_K` and `e_L` of `K` and `L` with their homology. -/
private def homologyComplexMap : K.homologyComplex ⟶ L.homologyComplex :=
  (homotopyEquiv K).inv ≫ f ≫ (homotopyEquiv L).hom

/-- For a quasi-isomorphism `f`, the map `G` is a quasi-isomorphism between complexes with zero
differentials, hence an isomorphism. -/
private instance isIso_homologyComplexMap [QuasiIso f] : IsIso (homologyComplexMap f) :=
  have : QuasiIso (homologyComplexMap f) := by rw [homologyComplexMap]; infer_instance
  isIso_of_quasiIso_of_d_eq_zero _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `f` is homotopic to `e_K ≫ G ≫ e_L⁻¹`, since `e_K ≫ e_K⁻¹` and `e_L ≫ e_L⁻¹` are homotopic to
the identities. -/
private def homotopyHomologyComplexMap :
    Homotopy ((homotopyEquiv K).hom ≫ homologyComplexMap f ≫ (homotopyEquiv L).inv) f :=
  (Homotopy.ofEq (by simp [homologyComplexMap])).trans
    (((homotopyEquiv K).homotopyHomInvId.compRight _).trans
      ((Homotopy.ofEq (Category.id_comp _)).trans
        (((homotopyEquiv L).homotopyHomInvId.compLeft f).trans
          (Homotopy.ofEq (Category.comp_id f)))))

/-- **A quasi-isomorphism of split complexes is a homotopy equivalence.**  Let `f : K ⟶ L` be a
quasi-isomorphism between complexes in an abelian category whose cycles split off their terms and
whose homology splits off their cycles, for instance complexes of vector spaces over a division
ring (see `TauCeti.Algebra.Homology.Semisimple`).  This is a homotopy equivalence with underlying
morphism `f` (`HomotopyEquiv.ofQuasiIso_hom`), together with a chosen homotopy inverse and chosen
homotopies. -/
def _root_.HomotopyEquiv.ofQuasiIso [QuasiIso f] : HomotopyEquiv K L :=
  (((homotopyEquiv K).trans ((HomotopyEquiv.ofIso (asIso (homologyComplexMap f))).trans
    (homotopyEquiv L).symm))).copy (homotopyHomologyComplexMap f)

/-- The homotopy equivalence `HomotopyEquiv.ofQuasiIso f` has underlying morphism `f`. -/
@[simp]
theorem _root_.HomotopyEquiv.ofQuasiIso_hom [QuasiIso f] : (HomotopyEquiv.ofQuasiIso f).hom = f :=
  (rfl)

end QuasiIso

end HomologicalComplex
