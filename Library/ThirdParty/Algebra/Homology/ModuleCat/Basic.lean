/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.RingTheory.Finiteness.Defs
public import Library.ThirdParty.Algebra.Homology.HomologicalComplex.Basic
public import Library.ThirdParty.LinearAlgebra.End.LocallyNilpotent

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/ModuleCat/Basic.lean). -/

public section

open CategoryTheory

namespace HomologicalComplex

/-- A chain map of complexes of modules sends cycles to cycles, on elements. -/
theorem Hom.d_apply_eq_zero_of_d_apply_eq_zero {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L) (i j : ι)
    (x : K.X i) (hx : (K.d i j).hom x = 0) : (L.d i j).hom ((φ.f i).hom x) = 0 :=
  (Hom.comm_apply φ i j x).trans ((congrArg _ hx).trans (map_zero _))

/-- In a complex of modules the differential of a differential vanishes, on elements. -/
theorem d_comp_d_apply {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat R) c) (i j l : ι) (x : K.X i) :
    K.d j l (K.d i j x) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  rfl

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat R) c) (n : ι)

/-- A complex of modules is exact in degree `j` exactly when the image of the incoming
differential `K.X i ⟶ K.X j` is the kernel of the outgoing differential `K.X j ⟶ K.X k`. -/
theorem exactAt_iff_range_eq_ker {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k) :
    K.ExactAt j ↔ LinearMap.range (K.d i j).hom = LinearMap.ker (K.d j k).hom :=
  (K.exactAt_iff' i j k hi hk).trans (ShortComplex.moduleCat_exact_iff_range_eq_ker _)

section BoundaryMap

variable {K L M : HomologicalComplex (ModuleCat R) c}

/-- A chain map of complexes of modules sends the image of the differential `K.X i ⟶ K.X j` into
the image of the differential `L.X i ⟶ L.X j`. -/
def Hom.boundaryMap (φ : K ⟶ L) (i j : ι) :
    LinearMap.range (K.d i j).hom →ₗ[R] LinearMap.range (L.d i j).hom :=
  (φ.f j).hom.restrict fun _ ⟨y, hy⟩ ↦ ⟨(φ.f i).hom y, by rw [Hom.comm_apply, hy]⟩

/-- The map on boundaries induced by a chain map is the restriction of the chain map. -/
@[simp]
theorem Hom.coe_boundaryMap (φ : K ⟶ L) (i j : ι) (x : LinearMap.range (K.d i j).hom) :
    (φ.boundaryMap i j x : L.X j) = (φ.f j).hom x :=
  (rfl)

/-- The identity chain map induces the identity on boundaries. -/
@[simp]
theorem Hom.boundaryMap_id (i j : ι) : (𝟙 K : K ⟶ K).boundaryMap i j = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The map on boundaries induced by a composite of chain maps is the composite of the induced
maps. -/
@[simp]
theorem Hom.boundaryMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) (i j : ι) :
    (φ ≫ ψ).boundaryMap i j = ψ.boundaryMap i j ∘ₗ φ.boundaryMap i j :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- If the differential `K.X i ⟶ K.X j` vanishes, the map on its image induced by a chain map is
zero. -/
@[simp]
theorem Hom.boundaryMap_eq_zero (φ : K ⟶ L) {i j : ι} (h : K.d i j = 0) :
    φ.boundaryMap i j = 0 :=
  LinearMap.ext fun ⟨_, x, hx⟩ ↦ Subtype.ext <| by simp [← hx, h]

end BoundaryMap

/-- The inclusion of the degree-`n` cycles of a homological complex of modules into its degree-`n`
term is injective. -/
lemma moduleCat_iCycles_injective : Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class map from the degree-`n` cycles of a homological complex of modules onto its
degree-`n` homology is surjective. -/
lemma moduleCat_homologyπ_surjective : Function.Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The differential out of degree `n` of a complex of modules kills every cycle of degree `n`, on
elements. -/
@[simp]
lemma moduleCat_d_iCycles_apply (m : ι) (z : K.cycles n) : K.d n m (K.iCycles n z) = 0 := by
  rw [← ModuleCat.comp_apply, K.iCycles_d]
  rfl

/-- The underlying element of the cycle `K.toCycles m n y` is the image `K.d m n y`, on
elements of complexes of modules. -/
@[simp]
lemma moduleCat_iCycles_toCycles_apply (m : ι) (y : K.X m) :
    K.iCycles n (K.toCycles m n y) = K.d m n y := by
  rw [← ModuleCat.comp_apply, toCycles_i]

/-- A chain map of complexes of modules acts on cycles as it does on the underlying elements. -/
@[simp]
lemma moduleCat_iCycles_cyclesMap_apply {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (z : K.cycles n) : L.iCycles n (cyclesMap φ n z) = φ.f n (K.iCycles n z) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]

variable {n} in
/-- A degree-`n` cycle of a homological complex of modules has zero homology class exactly when it
is a boundary, the image of an element of the term of degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_zero_iff {m : ι} (hm : c.prev n = m) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ y : K.X m, K.toCycles m n y = z := by
  refine ⟨(ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles m n) (K.homologyπ n) (K.toCycles_comp_homologyπ m n))
    (K.homologyIsCokernel m n hm)) z, ?_⟩
  rintro ⟨y, rfl⟩
  rw [← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  rfl

variable {n} in
/-- Two degree-`n` cycles of a complex of modules have the same homology class exactly when the
difference of their underlying elements is a boundary, the image of an element of the term of
degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_iff {m : ι} (hm : c.prev n = m) (z w : K.cycles n) :
    K.homologyπ n z = K.homologyπ n w ↔ ∃ y : K.X m, K.d m n y = K.iCycles n z - K.iCycles n w := by
  rw [← sub_eq_zero, ← map_sub, K.moduleCat_homologyπ_eq_zero_iff hm]
  refine exists_congr fun y ↦ ?_
  rw [← (K.moduleCat_iCycles_injective n).eq_iff, map_sub, moduleCat_iCycles_toCycles_apply]

variable {n} in
/-- An element `x` of `K.X n` killed by the differential `K.d n m` out of degree `n`, as a cycle
of degree `n`. -/
noncomputable def moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨x, by subst hm; exact hx⟩

/-- The cycle `K.moduleCatCyclesMk x m hm hx` has underlying element `x`. -/
@[simp]
lemma iCycles_moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.iCycles n (K.moduleCatCyclesMk x m hm hx) = x :=
  (K.sc n).moduleCatCyclesIso_inv_iCycles_apply _

section HomologyClass

variable {n} {m : ι} (hm : c.next n = m) {Z : Type*} [AddCommGroup Z] [Module R Z]
  (j : Z →ₗ[R] K.X n) (hj : ∀ z, K.d n m (j z) = 0)

/-- The homology class map of a linear map `j` into the degree-`n` term of a complex of modules
whose values are cycles. The source of `j` need not be a submodule of a module identified with the
term, so subcomplexes are covered. -/
noncomputable def moduleCatHomologyClass : Z →ₗ[R] K.homology n :=
  (K.homologyπ n).hom ∘ₗ (K.sc n).moduleCatCyclesIso.inv.hom ∘ₗ
    j.codRestrict _ fun z ↦ by subst hm; exact hj z

/-- The class of `z` is the homology class of the cycle `j z`. -/
lemma moduleCatHomologyClass_apply (z : Z) :
    K.moduleCatHomologyClass hm j hj z =
      K.homologyπ n (K.moduleCatCyclesMk (j z) m hm (hj z)) :=
  (rfl)

variable {K} in
/-- A chain map `φ` sends the class of `z` to the class of `g z` when it carries `j z` to
`j' (g z)`. -/
lemma homologyMap_moduleCatHomologyClass {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    {Z' : Type*} [AddCommGroup Z'] [Module R Z'] (j' : Z' →ₗ[R] L.X n)
    (hj' : ∀ z, L.d n m (j' z) = 0) (g : Z →ₗ[R] Z') (h : ∀ z, φ.f n (j z) = j' (g z)) (z : Z) :
    homologyMap φ n (K.moduleCatHomologyClass hm j hj z) =
      L.moduleCatHomologyClass hm j' hj' (g z) := by
  rw [moduleCatHomologyClass_apply, moduleCatHomologyClass_apply, ← ModuleCat.comp_apply,
    homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply L.moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk,
    iCycles_moduleCatCyclesMk, h]

end HomologyClass

section KerHomologyClass

/-- A degree-`n` cycle of a complex of modules, as an element of the kernel of the differential
`K.d n m`. -/
noncomputable def moduleCatCyclesToKer (m : ι) : K.cycles n →ₗ[R] LinearMap.ker (K.d n m).hom :=
  (K.iCycles n).hom.codRestrict _ fun y ↦ by
    exact K.moduleCat_d_iCycles_apply n m y

/-- The element of the kernel of `K.d n m` given by a cycle `y` is `K.iCycles n y`. -/
@[simp]
lemma coe_moduleCatCyclesToKer (m : ι) (y : K.cycles n) :
    (K.moduleCatCyclesToKer n m y : K.X n) = K.iCycles n y :=
  (rfl)

variable {n} {m : ι} (hm : c.next n = m)

/-- The homology class of an element of the kernel of the outgoing differential `K.d n m`. -/
noncomputable def moduleCatKerHomologyClass : LinearMap.ker (K.d n m).hom →ₗ[R] K.homology n :=
  K.moduleCatHomologyClass hm (Submodule.subtype _) fun z ↦ LinearMap.mem_ker.1 z.2

/-- The homology class of the kernel element given by a cycle `y` is the class of `y`. -/
@[simp]
lemma moduleCatKerHomologyClass_moduleCatCyclesToKer (y : K.cycles n) :
    K.moduleCatKerHomologyClass hm (K.moduleCatCyclesToKer n m y) = K.homologyπ n y := by
  rw [moduleCatKerHomologyClass, moduleCatHomologyClass_apply]
  congr 1
  exact K.moduleCat_iCycles_injective _
    ((K.iCycles_moduleCatCyclesMk _ _ _ _ _).trans (K.coe_moduleCatCyclesToKer n m y))

variable {K} in
/-- A chain map `φ` sends the homology class of an element `z` of the kernel of `K.d n m` to the
homology class of `φ z`. -/
@[simp]
lemma homologyMap_moduleCatKerHomologyClass {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (z : LinearMap.ker (K.d n m).hom) :
    homologyMap φ n (K.moduleCatKerHomologyClass hm z) =
      L.moduleCatKerHomologyClass hm
        ⟨φ.f n z, φ.d_apply_eq_zero_of_d_apply_eq_zero n m z z.2⟩ := by
  rw [moduleCatKerHomologyClass, moduleCatKerHomologyClass]
  exact homologyMap_moduleCatHomologyClass hm _ _ φ _ _
    ((φ.f n).hom.restrict (φ.d_apply_eq_zero_of_d_apply_eq_zero n m)) (fun _ ↦ rfl) z

end KerHomologyClass

variable {n} in
/-- Every degree-`n` homology class of a complex of modules is the class of an element killed by
the differential out of degree `n`. -/
lemma exists_homologyπ_moduleCatCyclesMk_eq (m : ι) (hm : c.next n = m) (z : K.homology n) :
    ∃ (x : K.X n) (hx : K.d n m x = 0), K.homologyπ n (K.moduleCatCyclesMk x m hm hx) = z := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n z
  have hz : K.d n m (K.iCycles n z) = 0 := K.moduleCat_d_iCycles_apply n m z
  exact ⟨_, hz,
    congrArg _ (K.moduleCat_iCycles_injective n (iCycles_moduleCatCyclesMk _ _ _ _ _ _))⟩

variable {n} in
/-- Two degree-`n` cycles of a complex of modules whose difference is a boundary have the same
homology class. -/
lemma moduleCat_homologyπ_eq_of_iCycles_sub_eq_d {z w : K.cycles n} {m : ι} (b : K.X m)
    (h : K.iCycles n z - K.iCycles n w = K.d m n b) : K.homologyπ n z = K.homologyπ n w := by
  have hb : z - w = K.toCycles m n b := K.moduleCat_iCycles_injective n <| by
    rw [map_sub, h, moduleCat_iCycles_toCycles_apply]
  rw [← sub_eq_zero, ← map_sub, hb, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

variable {K} in
/-- A chain map of complexes of modules sends the class of a cycle to the class of its image. -/
lemma homologyMap_homologyπ_moduleCatCyclesMk {L : HomologicalComplex (ModuleCat R) c}
    (φ : K ⟶ L) {n : ι} (x : K.X n) (m : ι) (hm : c.next n = m) (hx : K.d n m x = 0) :
    (homologyMap φ n).hom ((K.homologyπ n).hom (K.moduleCatCyclesMk x m hm hx)) =
      (L.homologyπ n).hom (L.moduleCatCyclesMk ((φ.f n).hom x) m hm
        (by rw [Hom.comm_apply, hx, map_zero])) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homologyπ_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  congr 1
  apply L.moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat R) c)} (hS : S.ShortExact)

/-- **The connecting map of a short exact sequence of complexes of modules, on classes.** Let `z₃`
be a cycle of `S.X₃` in degree `i`, `x₂` an element of `S.X₂` in degree `i` lifting it, and `z₁` a
cycle of `S.X₁` in degree `j` whose image in `S.X₂` is the differential of `x₂`.  Then the
connecting map sends the class of `z₃` to the class of `z₁`. -/
theorem moduleCat_δ_homologyπ (i j : ι) (hij : c.Rel i j) (z₃ : S.X₃.cycles i) (x₂ : S.X₂.X i)
    (hx₂ : (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃) (z₁ : S.X₁.cycles j)
    (hz₁ : (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) = (S.X₂.d i j).hom x₂) :
    (hS.δ i j hij).hom ((S.X₃.homologyπ i).hom z₃) = (S.X₁.homologyπ j).hom z₁ := by
  have hd₃ : (S.X₃.d i j).hom ((S.X₃.iCycles i).hom z₃) = 0 := by
    exact S.X₃.moduleCat_d_iCycles_apply i j z₃
  have key := hS.δ_apply i j hij ((S.X₃.iCycles i).hom z₃) hd₃ x₂ hx₂
    ((S.X₁.iCycles j).hom z₁) hz₁ (c.next j) rfl
  have h₃ : S.X₃.cyclesMk ((S.X₃.iCycles i).hom z₃) j (c.next_eq' hij) hd₃ = z₃ :=
    S.X₃.moduleCat_iCycles_injective i
      (HomologicalComplex.i_cyclesMk (C := ModuleCat R) S.X₃ _ j (c.next_eq' hij) hd₃)
  have h₁ : S.X₁.cyclesMk ((S.X₁.iCycles j).hom z₁) (c.next j) rfl
      (hS.d_eq_zero_of_f_eq_d_apply i j x₂ _ hz₁ _) = z₁ :=
    S.X₁.moduleCat_iCycles_injective j
      (HomologicalComplex.i_cyclesMk (C := ModuleCat R) S.X₁ _ (c.next j) rfl _)
  rw [h₃, h₁] at key
  exact key

/-- **Lifting a class along a prescribed boundary.** Let `x₃` be a degree-`i` homology class of
`S.X₃` and `z₁` a degree-`j` cycle of `S.X₁` whose class is the image of `x₃` under the connecting
map. Then some element `x₂` of `S.X₂` in degree `i` has differential the image of `z₁`, and maps
onto a cycle of `S.X₃` representing `x₃`. This is the converse of `moduleCat_δ_homologyπ`: the
boundary of the lift is prescribed on the nose, not only up to a boundary. -/
theorem moduleCat_exists_d_eq_of_δ_eq (i j : ι) (hij : c.Rel i j) (x₃ : S.X₃.homology i)
    (z₁ : S.X₁.cycles j) (h : (hS.δ i j hij).hom x₃ = (S.X₁.homologyπ j).hom z₁) :
    ∃ (x₂ : S.X₂.X i) (z₃ : S.X₃.cycles i),
      (S.X₂.d i j).hom x₂ = (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) ∧
        (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃ ∧ (S.X₃.homologyπ i).hom z₃ = x₃ := by
  have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  have hSj := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS j
  have : Epi (S.g.f i) := hSi.epi_g
  have : Mono (S.f.f j) := hSj.mono_f
  obtain ⟨z₃, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective i x₃
  obtain ⟨y₂, hy₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f i)).1 inferInstance
    ((S.X₃.iCycles i).hom z₃)
  have hdy₂ : (S.g.f j).hom ((S.X₂.d i j).hom y₂) = 0 := by
    rw [← HomologicalComplex.Hom.comm_apply, hy₂, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    simp
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S.X₁.X j, (S.f.f j).hom y₁ = (S.X₂.d i j).hom y₂ :=
    (ShortComplex.moduleCat_exact_iff _).1 hSj.exact _ hdy₂
  have hdy₁ : (S.X₁.d j (c.next j)).hom y₁ = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply i j y₂ y₁ hy₁ _
  have hδ := hS.moduleCat_δ_homologyπ i j hij z₃ y₂ hy₂
    (S.X₁.moduleCatCyclesMk y₁ (c.next j) rfl hdy₁)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; exact hy₁)
  rw [h] at hδ
  obtain ⟨b, hb'⟩ := (S.X₁.moduleCat_homologyπ_eq_iff (c.prev_eq' hij) _ _).1 hδ
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hb'
  refine ⟨y₂ + (S.f.f i).hom b, z₃, ?_, ?_, rfl⟩
  · rw [map_add, ← hy₁, HomologicalComplex.Hom.comm_apply, hb', map_sub, add_sub_cancel]
  · rw [map_add, hy₂, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, S.zero]
    simp

end CategoryTheory.ShortComplex.ShortExact
