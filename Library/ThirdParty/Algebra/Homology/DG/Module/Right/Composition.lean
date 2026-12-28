/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Complex
public import Library.ThirdParty.Algebra.Homology.Monoidal.Tensor.Differential

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/DG/Module/Right/Composition.lean). -/

public section

open CategoryTheory Limits MonoidalCategory MulOpposite

namespace TauCeti

universe u uR uA uM uN uP uQ

section cochains

variable {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P]

namespace dgRightModuleCochains

section

variable {ℳ : ℤ → Submodule R M}
  {ℳN : ℤ → Submodule R N}
  {ℳP : ℤ → Submodule R P}

/-- Composition of homogeneous right-module cochains. -/
def comp {p q j : ℤ}
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) :
    dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳP) j := by
  subst j
  exact ⟨g.1.comp f.1, by
    apply mem_iff.mpr
    rw [LinearMap.isHomogeneous_def]
    intro r x hx
    have := map_mem g (map_mem f hx)
    change g.1 (f.1 x) ∈ ℳP (r + (p + q))
    simpa only [add_assoc, add_comm q p] using this⟩

/-- Composition of homogeneous right-module cochains is pointwise composition. -/
@[simp]
theorem comp_apply {p q j : ℤ}
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) (x : M) :
    ((comp g f hpq).1 : M →ₗ[Aᵐᵒᵖ] P) x = g.1 (f.1 x) := by
  subst j
  rfl

@[simp]
theorem add_comp {p q j : ℤ}
    (g g' : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) : comp (g + g') f hpq = comp g f hpq + comp g' f hpq := by
  ext x
  simp only [comp_apply, Submodule.coe_add, LinearMap.add_apply]

@[simp]
theorem comp_add {p q j : ℤ}
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f f' : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) : comp g (f + f') hpq = comp g f hpq + comp g f' hpq := by
  ext x
  simp only [comp_apply, Submodule.coe_add, LinearMap.add_apply, map_add]

@[simp]
theorem zero_comp {p q j : ℤ}
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) :
    comp (0 : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
      f hpq = 0 := by
  ext x
  simp only [comp_apply, Submodule.coe_zero, LinearMap.zero_apply]

@[simp]
theorem comp_zero {p q j : ℤ}
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (hpq : p + q = j) :
    comp g (0 : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
      hpq = 0 := by
  ext x
  simp only [comp_apply, Submodule.coe_zero, LinearMap.zero_apply, map_zero]

@[simp]
theorem smul_comp {p q j : ℤ} (r : R)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) : comp (r • g) f hpq = r • comp g f hpq := by
  ext x
  simp only [comp_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply]

@[simp]
theorem comp_smul {p q j : ℤ} (r : R)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hpq : p + q = j) : comp g (r • f) hpq = r • comp g f hpq := by
  ext x
  simp only [comp_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply]
  exact g.1.map_smul_of_tower r (f.1 x)

/-- The degree-zero identity cochain of a graded right module. -/
def id :
    dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳ) 0 :=
  ⟨LinearMap.id, by
    apply mem_iff.mpr
    rw [LinearMap.isHomogeneous_def]
    intro p x hx
    change x ∈ ℳ (p + 0)
    simpa only [LinearMap.id_coe, id_eq, add_zero] using hx⟩

/-- The identity cochain acts as the identity map. -/
@[simp]
theorem id_apply (x : M) :
    ((id (R := R) (A := A) (ℳ := ℳ)).1 : M →ₗ[Aᵐᵒᵖ] M) x = x :=
  (rfl)

/-- Composing on the right with the identity cochain changes nothing. -/
@[simp]
theorem comp_id {p : ℤ}
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) p) :
    comp f (id (R := R) (A := A) (ℳ := ℳ)) (add_zero p) = f := by
  ext x
  simp only [comp_apply, id_apply]

/-- Composing on the left with the identity cochain changes nothing. -/
@[simp]
theorem id_comp {p : ℤ}
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) p) :
    comp (id (R := R) (A := A) (ℳ := ℳN)) f (zero_add p) = f := by
  ext x
  simp only [comp_apply, id_apply]

/-- Composition of homogeneous right-module cochains is associative. -/
@[simp]
theorem comp_assoc {Q : Type uQ} [AddCommGroup Q] [Module R Q] [Module Aᵐᵒᵖ Q]
    [IsScalarTower R Aᵐᵒᵖ Q]
    {ℳQ : ℤ → Submodule R Q}
    {r p q j : ℤ}
    (k : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳP) (ℳN := ℳQ) r)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q)
    (hrpq : (r + p) + q = j) :
    comp (comp k g rfl) f hrpq = comp k (comp g f rfl) (by omega) := by
  ext x
  simp only [comp_apply]

end

section gradedCommutator

variable {d : A →ₗ[R] A}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {ℳN : ℤ → Submodule R N} [DirectSum.Decomposition ℳN] {dN : N →ₗ[R] N}
  {ℳP : ℤ → Submodule R P} {dP : P →ₗ[R] P}
  (hMh : LinearMap.IsHomogeneous dM ℳ ℳ 1)
  (hMl : ∀ {q : ℤ} {x : M}, x ∈ ℳ q → ∀ a : A,
    dM (op a • x) = op a • dM x + q.negOnePow • (op (d a) • x))
  (hNh : LinearMap.IsHomogeneous dN ℳN ℳN 1)
  (hNl : ∀ {q : ℤ} {x : N}, x ∈ ℳN q → ∀ a : A,
    dN (op a • x) = op a • dN x + q.negOnePow • (op (d a) • x))
  (hPh : LinearMap.IsHomogeneous dP ℳP ℳP 1)
  (hPl : ∀ {q : ℤ} {x : P}, x ∈ ℳP q → ∀ a : A,
    dP (op a • x) = op a • dP x + q.negOnePow • (op (d a) • x))

/-- The graded commutator satisfies the graded Leibniz rule for composition of cochains, with
the sign carried by the degree of the outer factor.  Only the degree and the Leibniz rule of the
module differentials enter, so this is the Leibniz rule of the Hom differentials of both ordinary
and curved differential graded right modules. -/
theorem gradedCommutator_comp {p q : ℤ}
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q) :
    gradedCommutator hMh hMl hPh hPl (p + q) (comp g f rfl) =
      comp (gradedCommutator hNh hNl hPh hPl p g) f (by omega) +
        p.negOnePow • comp g (gradedCommutator hMh hMl hNh hNl q f) (by omega) := by
  ext x
  simp only [gradedCommutator_apply, comp_apply, map_sub, Submodule.coe_add,
    LinearMap.add_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply]
  have hmap (z : N) : g.1 (q.negOnePow • z) = q.negOnePow • g.1 z := by
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  rw [hmap, Int.negOnePow_add, smul_sub, smul_smul]
  abel

/-- The identity cochain is closed for the graded commutator. -/
@[simp]
theorem gradedCommutator_id :
    gradedCommutator hMh hMl hMh hMl 0 (id (R := R) (A := A) (ℳ := ℳ)) = 0 := by
  ext x
  simp only [gradedCommutator_apply, id_apply, Int.negOnePow_zero, one_smul, sub_self,
    Submodule.coe_zero, LinearMap.zero_apply]

end gradedCommutator

end dgRightModuleCochains

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
    [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {ℳN : ℤ → Submodule R N}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳN]
    [DirectSum.Decomposition ℳN] {dN : N →ₗ[R] N}
  {ℳP : ℤ → Submodule R P}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳP]
    [DirectSum.Decomposition ℳP] {dP : P →ₗ[R] P}
  {hM : IsDGRightModule h ℳ dM} {hN : IsDGRightModule h ℳN dN}
  {hP : IsDGRightModule h ℳP dP}

namespace dgRightModuleCochains

/-- The identity cochain is closed. -/
@[simp]
theorem differential_id (hM : IsDGRightModule h ℳ dM) :
    differential (hM := hM) (hN := hM) 0 (id (R := R) (A := A) (ℳ := ℳ)) = 0 := by
  ext x
  simpa only [gradedCommutator_apply, differential_apply] using
    LinearMap.congr_fun (congrArg Subtype.val (gradedCommutator_id hM.isHomogeneous hM.leibniz)) x

end dgRightModuleCochains

end cochains

variable {R A M N P : Type u}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
    [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {ℳN : ℤ → Submodule R N}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳN]
    [DirectSum.Decomposition ℳN] {dN : N →ₗ[R] N}
  {ℳP : ℤ → Submodule R P}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳP]
    [DirectSum.Decomposition ℳP] {dP : P →ₗ[R] P}
  {hM : IsDGRightModule h ℳ dM} {hN : IsDGRightModule h ℳN dN}
  {hP : IsDGRightModule h ℳP dP}

/-- Composition on a pair of homogeneous degrees, as a map out of the tensor product of the two
cochain modules. -/
noncomputable def dgRightModuleCochainCompTensor (p q j : ℤ) (hpq : p + q = j) :
    (dgRightModuleHomComplex hN hP).X p ⊗ (dgRightModuleHomComplex hM hN).X q ⟶
      (dgRightModuleHomComplex hM hP).X j :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun g f ↦ dgRightModuleCochains.comp g f hpq)
    (fun _ _ _ ↦ dgRightModuleCochains.add_comp _ _ _ hpq)
    (fun _ _ _ ↦ dgRightModuleCochains.smul_comp _ _ _ hpq)
    (fun _ _ _ ↦ dgRightModuleCochains.comp_add _ _ _ hpq)
    (fun _ _ _ ↦ dgRightModuleCochains.comp_smul _ _ _ hpq)

/-- On a pure tensor, homogeneous composition is ordinary composition of the underlying maps. -/
@[simp]
theorem dgRightModuleCochainCompTensor_tmul (p q j : ℤ) (hpq : p + q = j)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p)
    (f : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q) :
    ModuleCat.Hom.hom
        (A := ModuleCat.of R
            (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳN) (ℳN := ℳP) p) ⊗
          ModuleCat.of R
            (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳN) q))
        (B := ModuleCat.of R
          (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳP) j))
        (dgRightModuleCochainCompTensor (hM := hM) (hN := hN) (hP := hP) p q j hpq)
        (g ⊗ₜ f) = dgRightModuleCochains.comp g f hpq :=
  (rfl)

/-- The identity cochain, as a closed morphism from the tensor unit to the endomorphism Hom
complex. -/
noncomputable def dgRightModuleHomComplexUnit (hM : IsDGRightModule h ℳ dM) :
    𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ dgRightModuleHomComplex hM hM :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R
      (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳ) 0)
      (dgRightModuleCochains.id (R := R) (A := A) (ℳ := ℳ))))
    (fun i hi ↦ by
      replace hi : (0 : ℤ) + 1 = i := hi
      subst i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      rw [dgRightModuleHomComplex_d]
      change dgRightModuleCochains.differential (hM := hM) (hN := hM) 0
        (r • dgRightModuleCochains.id (R := R) (A := A) (ℳ := ℳ)) = 0
      rw [map_smul, dgRightModuleCochains.differential_id, smul_zero])

/-- The degree-zero component of the unit sends a scalar to that scalar multiple of the identity
cochain. -/
@[simp]
theorem dgRightModuleHomComplexUnit_f_zero_apply (hM : IsDGRightModule h ℳ dM) (r : R) :
    ModuleCat.Hom.hom
        (B := ModuleCat.of R
          (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳ) 0))
        ((dgRightModuleHomComplexUnit hM).f 0)
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{u} R))).inv r) =
      (r • dgRightModuleCochains.id (R := R) (A := A) (ℳ := ℳ) :
        ModuleCat.of R
          (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳ) 0)) := by
  rw [show (dgRightModuleHomComplexUnit hM).f 0 =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} R))).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton R
          (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳ) 0)
          (dgRightModuleCochains.id (R := R) (A := A) (ℳ := ℳ))) from
    HomologicalComplex.mkHomFromSingle_f _ _]
  change LinearMap.toSpanSingleton R
    (dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := ℳ) 0)
    (dgRightModuleCochains.id (R := R) (A := A) (ℳ := ℳ))
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{u} R))).hom
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (𝟙_ (ModuleCat.{u} R))).inv r)) =
      r • dgRightModuleCochains.id (R := R) (A := A) (ℳ := ℳ)
  rw [Iso.inv_hom_id_apply, LinearMap.toSpanSingleton_apply]

end TauCeti
