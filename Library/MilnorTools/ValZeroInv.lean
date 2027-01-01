/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.Homology.Curved.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Abelian
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Biproduct
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.ClosedCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cokernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Basic
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangle
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.DGCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Frobenius
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Graded
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.HomComplex
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Homotopy
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Kernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Shift
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Stable
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Suspension
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Triangulated
import all Library.ThirdParty.Algebra.Homology.DG.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Basic
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Complex
import all Library.ThirdParty.Algebra.Homology.Ginzburg.Basic
import all Library.ThirdParty.Algebra.Homology.Ginzburg.ThreeDimensional
import all Library.ThirdParty.Algebra.Homology.Monoidal.Summand
import all Library.ThirdParty.Algebra.Homology.Monoidal.Tensor.Differential
import all Library.ThirdParty.Algebra.Homology.SquareZero
public import Library.MilnorTools.AcyclicOfFinrank

@[expose] public section

/-!
# The functor `M ↦ M J` for a dg ideal `J`

HAND PROOF. Let `A` be a dg algebra over `ℂ` and let `J` be a two-sided homogeneous ideal with `d J
⊆ J`. For a right dg module `M` let `M J` be the submodule of the sums of the products `x a`, `a ∈
J`.

(1) `M J` is graded and closed under the differential: check this on the products `x a`, with `d(x
a) = (dx) a ± x (da)` (`UJ_dec`, `UJ_d`). An `A`-linear map `M → N` sends `M J` into `N J`. So
closed maps and homotopies restrict, and `M ↦ M J` is a functor on the homotopy category, with the
inclusion `M J → M` as a natural map (`GF`, `Gη`).

(2) The functor commutes with the shifts: `(M[n]) J` and `(M J)[n]` are the same submodule. The
identities for the shift by `0` and by `a + b` hold because all the maps are classes of closed maps
that are the identity on elements, and a map of the homotopy category is given by the values of such
a closed map (`Val.uniq`, `commShift_zero`, `commShift_add`).

(3) The functor is triangulated: for a closed map `f` the submodule `Cone(f) J` is `Cone(f | M J)`,
as sets of pairs. So the image of the cone triangle of `f` is isomorphic to the cone triangle of the
restriction (`Gcone`, `GtriIso`), and each distinguished triangle is isomorphic to a cone triangle.

The last part applies this to the Ginzburg algebra `Γ` of a quiver and `J = ker ε_i`, with `ε_i` the
projection to the simple module at the node `i`. It defines the properties that later files prove.
`GD_equiv`: if the functor maps the subcategory `D` into itself, is bijective on the maps between
objects of `D`, and each object of `D` is isomorphic to an image of an object of `D`, then it is an
equivalence of `D`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.haveILetI false

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable (𝒜 d) in
/-- a two-sided homogeneous ideal that the differential keeps -/
structure DGI where
  J : Submodule ℂ A
  left : ∀ a, ∀ x ∈ J, a * x ∈ J
  right : ∀ a, ∀ x ∈ J, x * a ∈ J
  hom : ∀ p, ∀ x ∈ J, (DirectSum.decompose 𝒜 x p : A) ∈ J
  dm : ∀ x ∈ J, d x ∈ J

variable (I : DGI 𝒜 d)

/-- the submodule `M J`: the sums of the products `x a`, `a ∈ J` -/
def UJ (M : Mdl h) : Submodule Aᵐᵒᵖ M where
  toAddSubmonoid := AddSubmonoid.closure {y | ∃ a ∈ I.J, ∃ x : M, y = op a • x}
  smul_mem' c y hy := by
    refine AddSubmonoid.closure_induction (motive := fun y _ => c • y ∈ AddSubmonoid.closure {y : M | ∃ a ∈ I.J, ∃ x : M, y = op a • x}) ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, x, rfl⟩
      exact AddSubmonoid.subset_closure ⟨a * c.unop, I.right _ _ ha, x, by rw [op_mul, op_unop, mul_smul]⟩
    · rw [smul_zero]; exact AddSubmonoid.zero_mem _
    · intro x y _ _ hx hy; rw [smul_add]; exact AddSubmonoid.add_mem _ hx hy

theorem UJ_mk (M : Mdl h) {a : A} (ha : a ∈ I.J) (x : M) : op a • x ∈ UJ I M := AddSubmonoid.subset_closure ⟨a, ha, x, rfl⟩

theorem UJ_ind (M : Mdl h) {p : M → Prop} (h1 : ∀ a ∈ I.J, ∀ x : M, p (op a • x)) (h0 : p 0) (h2 : ∀ x y, p x → p y → p (x + y)) {y : M} (hy : y ∈ UJ I M) : p y := by
  refine AddSubmonoid.closure_induction (motive := fun y _ => p y) ?_ h0 (fun x y _ _ => h2 x y) hy
  rintro _ ⟨a, ha, x, rfl⟩; exact h1 a ha x

theorem UJ_dec (M : Mdl h) (n : ℤ) {y : M} (hy : y ∈ UJ I M) : (DirectSum.decompose M.grading y n : M) ∈ UJ I M := by
  classical
  have h0 : (DirectSum.decompose M.grading (0 : M) n : M) ∈ UJ I M := by rw [DirectSum.decompose_zero]; exact Submodule.zero_mem _
  have h2 : ∀ x y : M, (DirectSum.decompose M.grading x n : M) ∈ UJ I M → (DirectSum.decompose M.grading y n : M) ∈ UJ I M → (DirectSum.decompose M.grading (x + y) n : M) ∈ UJ I M := fun x y hx hy => by
    rw [DirectSum.decompose_add]; exact Submodule.add_mem _ hx hy
  refine UJ_ind I M (p := fun y => (DirectSum.decompose M.grading y n : M) ∈ UJ I M) (fun a ha x => ?_) h0 h2 hy
  rw [← DirectSum.sum_support_decompose 𝒜 a, ← DirectSum.sum_support_decompose M.grading x, Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_induction _ (fun y => (DirectSum.decompose M.grading y n : M) ∈ UJ I M) h2 h0 fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_induction _ (fun y => (DirectSum.decompose M.grading y n : M) ∈ UJ I M) h2 h0 fun q _ => ?_
  have h1 := act_mem M (p := p) (q := q) rfl (DirectSum.decompose 𝒜 a p).2 (DirectSum.decompose M.grading x q).2
  by_cases hn : p + q = n
  · subst hn
    rw [DirectSum.decompose_of_mem_same _ h1]; exact UJ_mk I M (I.hom p a ha) _
  · rw [DirectSum.decompose_of_mem_ne _ h1 hn]; exact Submodule.zero_mem _

theorem UJ_d (M : Mdl h) {y : M} (hy : y ∈ UJ I M) : M.differential y ∈ UJ I M := by
  classical
  refine UJ_ind I M (p := fun y => M.differential y ∈ UJ I M) ?_ ?_ ?_ hy
  · intro a ha x
    rw [← DirectSum.sum_support_decompose M.grading x, Finset.smul_sum, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [M.isCurvedDGRightModule.leibniz (DirectSum.decompose M.grading x q).2, Units.smul_def]
    exact Submodule.add_mem _ (UJ_mk I M ha _) (zsmul_mem (UJ_mk I M (I.dm a ha) _) _)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy

theorem UJ_map {M N : Mdl h} (f : M →ₗ[Aᵐᵒᵖ] N) {y : M} (hy : y ∈ UJ I M) : f y ∈ UJ I N := by
  refine UJ_ind I M (p := fun y => f y ∈ UJ I N) ?_ ?_ ?_ hy
  · intro a ha x; rw [map_smul]; exact UJ_mk I N ha _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy

noncomputable abbrev GM (M : Mdl h) : Mdl h := sub M (UJ I M) (fun p _ hx => UJ_dec I M p hx) fun _ hx => UJ_d I M hx

/-- the inclusion `M J → M` -/
noncomputable def Gi (M : Mdl h) : Cl (GM I M) M := subι M (UJ I M) (fun p _ hx => UJ_dec I M p hx) fun _ hx => UJ_d I M hx

theorem Gi_apply (M : Mdl h) (x : GM I M) : closedHom (Gi I M) x = x.1 := subι_apply M _ _ _ x

/-- the restriction of a closed map -/
noncomputable def Gc {M N : Mdl h} (f : Cl M N) : Cl (GM I M) (GM I N) :=
  closedHomOf (M := GM I M) (N := GM I N) (LinearMap.restrict (closedHom f) (p := UJ I M) (q := UJ I N) fun _ hx => UJ_map I _ hx) (fun p x hx => closedHom_mem f (show x.1 ∈ M.grading p from hx))
    fun x => Subtype.ext (differential_closedHom f x.1)

theorem Gc_apply {M N : Mdl h} (f : Cl M N) (x : GM I M) : (closedHom (Gc I f) x).1 = closedHom f x.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := GM I M) (N := GM I N) _ _ _) x)

/-- the restriction of a homotopy -/
noncomputable def Gk {M N : Mdl h} (k : Cm M N) : Cm (GM I M) (GM I N) :=
  ⟨LinearMap.restrict k.1 (p := UJ I M) (q := UJ I N) fun _ hx => UJ_map I _ hx, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => dgRightModuleCochains.map_mem k (show x.1 ∈ M.grading p from hx))⟩

theorem Gc_congr {M N : Mdl h} {f g : Cl M N} (e : Hm f = Hm g) : Hm (Gc I f) = Hm (Gc I g) := by
  obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 e
  refine (quotient_map_eq_iff_exists_homotopy _ _).2 ⟨Gk I k, fun x => Subtype.ext ?_⟩
  exact (congrArg₂ (· - ·) (Gc_apply I f x) (Gc_apply I g x)).trans (hk x.1)

theorem Hm_comp {M N P : Mdl h} (f : Cl M N) (g : Cl N P) : Hm (f ≫ g) = Hm f ≫ Hm g := (dgClosedToHomotopy ℂ).map_comp f g

theorem Hm_id (M : Mdl h) : Hm (𝟙 _ : Cl M M) = 𝟙 (Hof M) := (dgClosedToHomotopy ℂ).map_id _

theorem Hm_add {M N : Mdl h} (f g : Cl M N) : Hm (f + g) = Hm f + Hm g := (dgClosedToHomotopy ℂ).map_add

theorem Hm_smul {M N : Mdl h} (c : ℂ) (f : Cl M N) : Hm (c • f) = c • Hm f := (dgClosedToHomotopy ℂ).map_smul c f

theorem Gc_id (M : Mdl h) : Gc I (𝟙 _ : Cl M M) = 𝟙 _ := by
  refine closedHom_ext fun x => Subtype.ext ((Gc_apply I _ x).trans ?_)
  exact (LinearMap.congr_fun (closedHom_id M) x.1).trans (congrArg Subtype.val (LinearMap.congr_fun (closedHom_id (GM I M)) x)).symm

theorem Gc_comp {M N P : Mdl h} (f : Cl M N) (g : Cl N P) : Gc I (f ≫ g) = Gc I f ≫ Gc I g := by
  refine closedHom_ext fun x => Subtype.ext ((Gc_apply I _ x).trans ?_)
  have h1 := (Gc_apply I g (closedHom (Gc I f) x)).trans (congrArg (closedHom g) (Gc_apply I f x))
  exact (LinearMap.congr_fun (closedHom_comp f g) x.1).trans (h1.symm.trans (congrArg Subtype.val (LinearMap.congr_fun (closedHom_comp (Gc I f) (Gc I g)) x)).symm)

/-- a map of the homotopy category is the class of a closed map -/
theorem rep' {E F : Ho h} (f : E ⟶ F) : ∃ g : Cl E.obj F.obj, Hm g = f := rep (M := E.obj) (N := F.obj) f

/-- the action on the maps of the homotopy category -/
noncomputable def Gm' {E F : Ho h} (f : E ⟶ F) : Hof (GM I E.obj) ⟶ Hof (GM I F.obj) := Hm (Gc I (rep' f).choose)

theorem Gm'_Hm {M N : Mdl h} (f : Cl M N) : Gm' I (E := Hof M) (F := Hof N) (Hm f) = Hm (Gc I f) := Gc_congr I (rep' (E := Hof M) (F := Hof N) (Hm f)).choose_spec

theorem Gm'_id (E : Ho h) : Gm' I (𝟙 E) = 𝟙 _ := by
  refine (congrArg (Gm' I (E := E) (F := E)) (Hm_id E.obj).symm).trans ((Gm'_Hm I _).trans ?_)
  rw [Gc_id, Hm_id]

theorem Gm'_comp {M N P : Mdl h} (f : Hof M ⟶ Hof N) (g : Hof N ⟶ Hof P) : Gm' I (f ≫ g) = Gm' I f ≫ Gm' I g := by
  obtain ⟨f, rfl⟩ := rep (M := M) (N := N) f
  obtain ⟨g, rfl⟩ := rep (M := N) (N := P) g
  exact (congrArg (Gm' I (E := Hof M) (F := Hof P)) (Hm_comp f g).symm).trans ((Gm'_Hm I _).trans ((congrArg Hm (Gc_comp I f g)).trans ((Hm_comp _ _).trans (congrArg₂ (· ≫ ·) (Gm'_Hm I f) (Gm'_Hm I g)).symm)))

theorem Gm'_comp' : ∀ {E F G : Ho h} (f : E ⟶ F) (g : F ⟶ G), Gm' I (f ≫ g) = Gm' I f ≫ Gm' I g
  | ⟨_⟩, ⟨_⟩, ⟨_⟩, f, g => Gm'_comp I f g

variable (h) in
/-- the functor `M ↦ M J` on the homotopy category -/
@[implicit_reducible]
noncomputable def GF : Ho h ⥤ Ho h where
  obj E := Hof (GM I E.obj)
  map {E F} f := Gm' I f
  map_id E := Gm'_id I E
  map_comp {E F G} f g := Gm'_comp' I f g

theorem GF_map {M N : Mdl h} (f : Cl M N) : (GF h I).map (Hm f) = Hm (Gc I f) := Gm'_Hm I f

instance : (GF h I).Additive where
  map_add {E F f g} := by
    obtain ⟨f, rfl⟩ := rep (M := E.obj) (N := F.obj) f
    obtain ⟨g, rfl⟩ := rep (M := E.obj) (N := F.obj) g
    have h1 := GF_map I (f + g)
    rw [Hm_add] at h1
    refine h1.trans (Eq.trans ?_ (congrArg₂ (· + ·) (GF_map I f) (GF_map I g)).symm)
    refine Eq.trans ?_ (Hm_add _ _)
    congr 1
    refine closedHom_ext fun x => Subtype.ext ?_
    rw [Gc_apply, closedHom_add, closedHom_add, LinearMap.add_apply, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (Gc_apply I f x) (Gc_apply I g x)).symm

instance : (GF h I).Linear ℂ where
  map_smul {E F} f c := by
    obtain ⟨f, rfl⟩ := rep (M := E.obj) (N := F.obj) f
    have h1 := GF_map I (c • f)
    rw [Hm_smul] at h1
    refine h1.trans (Eq.trans ?_ (congrArg (c • ·) (GF_map I f)).symm)
    refine Eq.trans ?_ (Hm_smul _ _)
    congr 1
    refine closedHom_ext fun x => Subtype.ext ?_
    rw [Gc_apply, closedHom_smul, closedHom_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    exact (congrArg (c • ·) (Gc_apply I f x)).symm

theorem Gi_nat {M N : Mdl h} (f : Hof M ⟶ Hof N) : Gm' I f ≫ Hm (Gi I N) = Hm (Gi I M) ≫ f := by
  obtain ⟨f, rfl⟩ := rep (M := M) (N := N) f
  refine (congrArg (· ≫ Hm (Gi I N)) (Gm'_Hm I f)).trans ((Hm_comp _ _).symm.trans (Eq.trans ?_ (Hm_comp _ _)))
  congr 1
  refine closedHom_ext fun x => ?_
  rw [closedHom_comp, closedHom_comp, LinearMap.comp_apply, LinearMap.comp_apply, Gi_apply, Gi_apply, Gc_apply]

theorem Gi_nat' : ∀ {E F : Ho h} (f : E ⟶ F), Gm' I f ≫ Hm (Gi I F.obj) = Hm (Gi I E.obj) ≫ f
  | ⟨_⟩, ⟨_⟩, f => Gi_nat I f

variable (h) in
/-- the natural inclusion `M J → M` -/
noncomputable def Gη : GF h I ⟶ 𝟭 (Ho h) where
  app E := Hm (Gi I E.obj)
  naturality E F f := Gi_nat' I f

end Gen

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable (I : DGI 𝒜 d)

theorem Hm_ext {M N : Mdl h} {f g : Cl M N} (e : ∀ x, closedHom f x = closedHom g x) : Hm f = Hm g := congrArg Hm (closedHom_ext e)

theorem shift_Hm {M N : Mdl h} (f : Cl M N) (n : ℤ) : (shiftFunctor (Ho h) n).map (Hm f) = Hm (M := M.shift n) (N := N.shift n) ((closedShiftFunctor n).map f) := homotopyShiftFunctor_map_quotient n f

theorem closedZero (M : Mdl h) : (shiftFunctorZero (ForgetEnrichment (CochainComplex (ModuleCat ℂ) ℤ) (Mdl h)) ℤ).hom.app (ForgetEnrichment.of _ M) = (closedShiftZeroIso M).hom := by
  rw [ShiftMkCore.shiftFunctorZero_eq]; rfl

theorem closedAdd (M : Mdl h) (a b : ℤ) : (shiftFunctorAdd (ForgetEnrichment (CochainComplex (ModuleCat ℂ) ℤ) (Mdl h)) a b).hom.app (ForgetEnrichment.of _ M) = (closedShiftAddIso M a b).hom := by
  rw [ShiftMkCore.shiftFunctorAdd_eq]; rfl

theorem szero (M : Mdl h) : (shiftFunctorZero (Ho h) ℤ).hom.app (Hof M) = Hm (M := M.shift 0) (N := M) (closedShiftZeroIso M).hom := by
  have h1 := shiftFunctorZero_hom_app_obj_of_induced (dgClosedToHomotopy (C := Mdl h) ℂ) ℤ (homotopyShiftFunctor (h := h.isCurvedDGAlgebra_zero))
    (fun n ↦ (dgShiftFunctor (h := h.isCurvedDGAlgebra_zero) n).forgetCompDgClosedToHomotopyIso.symm) (ForgetEnrichment.of _ M)
  refine h1.trans ((Category.id_comp _).trans ?_)
  exact congrArg Hm (closedZero M)

theorem sadd (M : Mdl h) (a b : ℤ) : (shiftFunctorAdd (Ho h) a b).hom.app (Hof M) = Hm (M := M.shift (a + b)) (N := (M.shift a).shift b) (closedShiftAddIso M a b).hom := by
  have h1 := shiftFunctorAdd_hom_app_obj_of_induced (dgClosedToHomotopy (C := Mdl h) ℂ) (homotopyShiftFunctor (h := h.isCurvedDGAlgebra_zero))
    (fun n ↦ (dgShiftFunctor (h := h.isCurvedDGAlgebra_zero) n).forgetCompDgClosedToHomotopyIso.symm) a b (ForgetEnrichment.of _ M)
  refine h1.trans ((Category.id_comp _).trans ?_)
  refine (congrArg₂ (· ≫ ·) (congrArg Hm (closedAdd M a b)) ?_).trans (Category.comp_id _)
  refine (Category.id_comp _).trans ?_
  exact (homotopyShiftFunctor b).map_id _

abbrev Ci (M N : Mdl h) := ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) M ≅ ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) N

/-- `(M[n]) J = (M J)[n]` -/
noncomputable def Gs (M : Mdl h) (n : ℤ) : Ci (h := h) (GM (h := h) I (M.shift n)) ((GM I M).shift n) :=
  closedIsoOf (M := GM (h := h) I (M.shift n)) (N := (GM I M).shift n) (LinearEquiv.refl Aᵐᵒᵖ (UJ I M))
    (fun p x => by
      rw [shift_grading]
      show x.1 ∈ (M.shift n).grading p ↔ x.1 ∈ M.grading (p + n)
      rw [shift_grading])
    (fun x => by
      rw [shift_differential_apply]
      refine Subtype.ext ?_
      show n.negOnePow • M.differential x.1 = (M.shift n).differential x.1
      rw [shift_differential_apply])

theorem Gs_hom (M : Mdl h) (n : ℤ) (x : GM (h := h) I (M.shift n)) : (closedHom (Gs I M n).hom x : UJ I M).1 = x.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedIsoOf_hom (M := GM (h := h) I (M.shift n)) (N := (GM I M).shift n) (LinearEquiv.refl Aᵐᵒᵖ (UJ I M)) _ _) x)

theorem Gs_nat {M N : Mdl h} (n : ℤ) (f : Hof M ⟶ Hof N) : Gm' I ((shiftFunctor (Ho h) n).map f) ≫ Hm (Gs I N n).hom = Hm (Gs I M n).hom ≫ (shiftFunctor (Ho h) n).map (Gm' I f) := by
  obtain ⟨f, rfl⟩ := rep (M := M) (N := N) f
  have h1 : Gm' I ((shiftFunctor (Ho h) n).map (Hm f)) = Hm (Gc (h := h) I (M := M.shift n) (N := N.shift n) ((closedShiftFunctor n).map f)) := (congrArg (Gm' I) (shift_Hm f n)).trans (Gm'_Hm (h := h) I (M := M.shift n) (N := N.shift n) _)
  have h2 : (shiftFunctor (Ho h) n).map (Gm' I (Hm f)) = Hm (M := (GM I M).shift n) (N := (GM I N).shift n) ((closedShiftFunctor n).map (Gc I f)) := (congrArg (shiftFunctor (Ho h) n).map (Gm'_Hm I f)).trans (shift_Hm (Gc I f) n)
  refine (congrArg (· ≫ Hm (Gs I N n).hom) h1).trans (((Hm_comp _ _).symm.trans (Hm_ext fun x => ?_)).trans ((Hm_comp _ _).trans (congrArg (Hm (Gs I M n).hom ≫ ·) h2).symm))
  refine Subtype.ext ?_
  have e1 := LinearMap.congr_fun (closedHom_comp (Gc (h := h) I (M := M.shift n) (N := N.shift n) ((closedShiftFunctor n).map f)) (Gs I N n).hom) x
  have e2 := LinearMap.congr_fun (closedHom_comp (Gs I M n).hom ((closedShiftFunctor n).map (Gc I f))) x
  refine (congrArg (Subtype.val (p := (· ∈ UJ I N))) e1).trans (Eq.trans ?_ (congrArg (Subtype.val (p := (· ∈ UJ I N))) e2).symm)
  refine (Gs_hom I N n _).trans ((Gc_apply (h := h) I (M := M.shift n) (N := N.shift n) _ x).trans ?_)
  refine (LinearMap.congr_fun (closedHom_closedShiftFunctor_map n f) x.1).trans ?_
  refine Eq.trans ?_ (congrArg (Subtype.val (p := (· ∈ UJ I N))) (LinearMap.congr_fun (closedHom_closedShiftFunctor_map n (Gc I f)) (closedHom (Gs I M n).hom x))).symm
  exact ((Gc_apply I f _).trans (congrArg (closedHom f) (Gs_hom I M n x))).symm

theorem Gs_nat' (n : ℤ) : ∀ {E F : Ho h} (f : E ⟶ F), Gm' I ((shiftFunctor (Ho h) n).map f) ≫ Hm (Gs I F.obj n).hom = Hm (Gs I E.obj n).hom ≫ (shiftFunctor (Ho h) n).map (Gm' I f)
  | ⟨_⟩, ⟨_⟩, f => Gs_nat I n f

/-- the isomorphism `(E[n]) J = (E J)[n]`, natural in `E` -/
noncomputable def GsIso (n : ℤ) : shiftFunctor (Ho h) n ⋙ GF h I ≅ GF h I ⋙ shiftFunctor (Ho h) n :=
  NatIso.ofComponents (fun E => (dgClosedToHomotopy ℂ).mapIso (Gs I E.obj n)) fun f => Gs_nat' I n f

/-- the map `f` of the homotopy category is the class of a closed map with the values `φ` -/
def Val {M N : Mdl h} (f : Hof M ⟶ Hof N) (φ : M → N) : Prop := ∃ g : Cl M N, Hm g = f ∧ ∀ x, closedHom g x = φ x

theorem Val.uniq {M N : Mdl h} {f g : Hof M ⟶ Hof N} {φ ψ : M → N} (hf : Val f φ) (hg : Val g ψ) (e : ∀ x, φ x = ψ x) : f = g := by
  obtain ⟨f, rfl, hf⟩ := hf
  obtain ⟨g, rfl, hg⟩ := hg
  exact Hm_ext fun x => (hf x).trans ((e x).trans (hg x).symm)

theorem Val.comp {M N P : Mdl h} {f : Hof M ⟶ Hof N} {g : Hof N ⟶ Hof P} {φ : M → N} {ψ : N → P} (hf : Val f φ) (hg : Val g ψ) : Val (f ≫ g) fun x => ψ (φ x) := by
  obtain ⟨f, rfl, hf⟩ := hf
  obtain ⟨g, rfl, hg⟩ := hg
  refine ⟨f ≫ g, Hm_comp f g, fun x => ?_⟩
  rw [closedHom_comp, LinearMap.comp_apply, hf, hg]

theorem Val.inv {M N : Mdl h} (e : Hof M ≅ Hof N) {φ : M → N} {ψ : N → M} (g : Cl N M) (h1 : Val e.hom φ) (h2 : ∀ x, closedHom g x = ψ x) (h3 : ∀ x, φ (ψ x) = x) : Val e.inv ψ := by
  refine ⟨g, ?_, h2⟩
  have h4 : Hm g ≫ e.hom = 𝟙 _ := (Val.comp ⟨g, rfl, h2⟩ h1).uniq (ψ := id) ⟨𝟙 _, Hm_id N, fun x => LinearMap.congr_fun (closedHom_id N) x⟩ h3
  rw [← Category.comp_id (Hm g), ← e.hom_inv_id, ← Category.assoc, h4, Category.id_comp]

theorem Val.map {M N : Mdl h} {f : Hof M ⟶ Hof N} {φ : M → N} (hf : Val f φ) (ψ : GM I M → GM I N) (e : ∀ x, (ψ x).1 = φ x.1) : Val (M := GM I M) (N := GM I N) ((GF h I).map f) ψ := by
  obtain ⟨f, rfl, hf⟩ := hf
  exact ⟨Gc I f, (GF_map I f).symm, fun x => Subtype.ext ((Gc_apply I f x).trans ((hf _).trans (e x).symm))⟩

theorem Val.shift {M N : Mdl h} {f : Hof M ⟶ Hof N} {φ : M → N} (hf : Val f φ) (n : ℤ) : Val (M := M.shift n) (N := N.shift n) ((shiftFunctor (Ho h) n).map f) φ := by
  obtain ⟨f, rfl, hf⟩ := hf
  exact ⟨(closedShiftFunctor n).map f, (shift_Hm f n).symm, fun x => (LinearMap.congr_fun (closedHom_closedShiftFunctor_map n f) x).trans (hf x)⟩

theorem Val_Gs (M : Mdl h) (n : ℤ) : Val (M := GM (h := h) I (M.shift n)) (N := (GM I M).shift n) ((GsIso I n).hom.app (Hof M)) (fun x : UJ I M => (x : UJ I M)) :=
  ⟨(Gs I M n).hom, rfl, fun x => Subtype.ext (Gs_hom I M n x)⟩

theorem Val_zero (M : Mdl h) : Val (M := M.shift 0) (N := M) ((shiftFunctorZero (Ho h) ℤ).hom.app (Hof M)) (fun x : M => x) :=
  ⟨(closedShiftZeroIso M).hom, (szero M).symm, fun x => LinearMap.congr_fun (closedHom_closedShiftZeroIso_hom M) x⟩

theorem Val_zero_inv (M : Mdl h) : Val (M := M) (N := M.shift 0) ((shiftFunctorZero (Ho h) ℤ).inv.app (Hof M)) (fun x : M => x) :=
  Val.inv (M := M.shift 0) (N := M) ((shiftFunctorZero (Ho h) ℤ).app (Hof M)) (closedShiftZeroIso M).inv (Val_zero M) (fun x => LinearMap.congr_fun (closedHom_closedShiftZeroIso_inv M) x) fun _ => rfl

theorem Val_add (M : Mdl h) (a b : ℤ) : Val (M := M.shift (a + b)) (N := (M.shift a).shift b) ((shiftFunctorAdd (Ho h) a b).hom.app (Hof M)) (fun x : M => x) :=
  ⟨(closedShiftAddIso M a b).hom, (sadd M a b).symm, fun x => LinearMap.congr_fun (closedHom_closedShiftAddIso_hom M a b) x⟩

theorem Val_add_inv (M : Mdl h) (a b : ℤ) : Val (M := (M.shift a).shift b) (N := M.shift (a + b)) ((shiftFunctorAdd (Ho h) a b).inv.app (Hof M)) (fun x : M => x) :=
  Val.inv (M := M.shift (a + b)) (N := (M.shift a).shift b) ((shiftFunctorAdd (Ho h) a b).app (Hof M)) (closedShiftAddIso M a b).inv (Val_add M a b) (fun x => LinearMap.congr_fun (closedHom_closedShiftAddIso_inv M a b) x) fun _ => rfl

theorem commShift_zero : GsIso I 0 = Functor.CommShift.isoZero (GF h I) ℤ := by
  refine Iso.ext (NatTrans.ext (funext ?_))
  rintro ⟨M⟩
  rw [Functor.CommShift.isoZero_hom_app]
  exact Val.uniq (M := GM (h := h) I (M.shift 0)) (N := (GM I M).shift 0) (Val_Gs I M 0) (Val.comp (N := GM I M) (Val.map (h := h) I (M := M.shift 0) (N := M) (Val_zero M) (fun x : UJ I M => (x : UJ I M)) fun _ => rfl) (Val_zero_inv (GM I M))) fun _ => rfl

/-- `Val` for objects of the homotopy category -/
def Vl {E F : Ho h} (f : E ⟶ F) (φ : E.obj → F.obj) : Prop := ∃ g : Cl E.obj F.obj, Hm g = f ∧ ∀ x, closedHom g x = φ x

theorem Vl.uniq {E F : Ho h} {f g : E ⟶ F} {φ ψ : E.obj → F.obj} (hf : Vl f φ) (hg : Vl g ψ) (e : ∀ x, φ x = ψ x) : f = g := by
  obtain ⟨f, rfl, hf⟩ := hf
  obtain ⟨g, rfl, hg⟩ := hg
  exact Hm_ext fun x => (hf x).trans ((e x).trans (hg x).symm)

theorem Vl.comp : ∀ {E F G : Ho h} {f : E ⟶ F} {g : F ⟶ G} {φ : E.obj → F.obj} {ψ : F.obj → G.obj}, Vl f φ → Vl g ψ → Vl (f ≫ g) fun x => ψ (φ x)
  | ⟨_⟩, ⟨_⟩, ⟨_⟩, _, _, _, _, hf, hg => Val.comp hf hg

theorem commShift_add_1 (M : Mdl h) (a b : ℤ) : Val (M := GM (h := h) I (M.shift (a + b))) (N := GM (h := h) I ((M.shift a).shift b)) ((GF h I).map ((shiftFunctorAdd (Ho h) a b).hom.app (Hof M))) fun x : UJ I M => (x : UJ I M) :=
  Val.map (h := h) I (M := M.shift (a + b)) (N := (M.shift a).shift b) (Val_add M a b) (fun x : UJ I M => (x : UJ I M)) fun _ => rfl

theorem commShift_add_3 (M : Mdl h) (a b : ℤ) : Val (M := (GM (h := h) I (M.shift a)).shift b) (N := ((GM I M).shift a).shift b) ((shiftFunctor (Ho h) b).map ((GsIso I a).hom.app (Hof M))) fun x : UJ I M => (x : UJ I M) :=
  Val.shift (M := GM (h := h) I (M.shift a)) (N := (GM I M).shift a) (Val_Gs I M a) b

theorem commShift_add_5 (E : Ho h) (a b : ℤ) : (GsIso I (a + b)).hom.app E = (GF h I).map ((shiftFunctorAdd (Ho h) a b).hom.app E) ≫ (GsIso I b).hom.app ((shiftFunctor (Ho h) a).obj E) ≫
    (shiftFunctor (Ho h) b).map ((GsIso I a).hom.app E) ≫ (shiftFunctorAdd (Ho h) a b).inv.app ((GF h I).obj E) := by
  have h1 : Vl ((GF h I).map ((shiftFunctorAdd (Ho h) a b).hom.app E)) fun x : UJ I E.obj => (x : UJ I E.obj) := commShift_add_1 I E.obj a b
  have h2 : Vl ((GsIso I b).hom.app ((shiftFunctor (Ho h) a).obj E)) fun x : UJ I E.obj => (x : UJ I E.obj) := Val_Gs (h := h) I (E.obj.shift a) b
  have h3 : Vl ((shiftFunctor (Ho h) b).map ((GsIso I a).hom.app E)) fun x : UJ I E.obj => (x : UJ I E.obj) := commShift_add_3 I E.obj a b
  have h4 : Vl ((shiftFunctorAdd (Ho h) a b).inv.app ((GF h I).obj E)) fun x : UJ I E.obj => (x : UJ I E.obj) := Val_add_inv (GM I E.obj) a b
  have h0 : Vl ((GsIso I (a + b)).hom.app E) fun x : UJ I E.obj => (x : UJ I E.obj) := Val_Gs I E.obj (a + b)
  exact Vl.uniq h0 (Vl.comp h1 (Vl.comp h2 (Vl.comp h3 h4))) fun _ => rfl

theorem commShift_add (a b : ℤ) : GsIso I (a + b) = Functor.CommShift.isoAdd (GsIso (h := h) I a) (GsIso I b) := by
  refine Iso.ext (NatTrans.ext (funext ?_))
  intro E
  rw [Functor.CommShift.isoAdd_hom_app]
  exact commShift_add_5 I E a b

noncomputable instance : (GF h I).CommShift ℤ where
  commShiftIso n := GsIso I n
  commShiftIso_zero := commShift_zero I
  commShiftIso_add := commShift_add I

theorem UJ_cone {M N : Mdl h} (f : Cl M N) (x : M × N) : x ∈ UJ (h := h) I (cone f) ↔ x.1 ∈ UJ I M ∧ x.2 ∈ UJ I N := by
  constructor
  · intro hx
    refine UJ_ind (h := h) I (cone f) (p := fun x : M × N => x.1 ∈ UJ I M ∧ x.2 ∈ UJ I N) ?_ ?_ ?_ hx
    · exact fun a ha x => ⟨UJ_mk I M ha (x : M × N).1, UJ_mk I N ha (x : M × N).2⟩
    · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · exact fun x y hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  · rintro ⟨h1, h2⟩
    have e1 : ((x.1, 0) : M × N) ∈ UJ (h := h) I (cone f) := by
      refine UJ_ind I M (p := fun y => ((y, 0) : M × N) ∈ UJ (h := h) I (cone f)) ?_ ?_ ?_ h1
      · intro a ha y
        have := UJ_mk (h := h) I (cone f) ha ((y, 0) : M × N)
        refine (?_ : ((op a • y, 0) : M × N) = op a • ((y, 0) : M × N)) ▸ this
        exact Prod.ext rfl (smul_zero _).symm
      · exact Submodule.zero_mem (UJ (h := h) I (cone f))
      · intro y z hy hz
        refine (?_ : ((y + z, 0) : M × N) = (y, 0) + (z, 0)) ▸ Submodule.add_mem (UJ (h := h) I (cone f)) hy hz
        exact Prod.ext rfl (add_zero _).symm
    have e2 : ((0, x.2) : M × N) ∈ UJ (h := h) I (cone f) := by
      refine UJ_ind I N (p := fun y => ((0, y) : M × N) ∈ UJ (h := h) I (cone f)) ?_ ?_ ?_ h2
      · intro a ha y
        have := UJ_mk (h := h) I (cone f) ha ((0, y) : M × N)
        refine (?_ : ((0, op a • y) : M × N) = op a • ((0, y) : M × N)) ▸ this
        exact Prod.ext (smul_zero _).symm rfl
      · exact Submodule.zero_mem (UJ (h := h) I (cone f))
      · intro y z hy hz
        refine (?_ : ((0, y + z) : M × N) = (0, y) + (0, z)) ▸ Submodule.add_mem (UJ (h := h) I (cone f)) hy hz
        exact Prod.ext (add_zero _).symm rfl
    refine (?_ : ((x.1, 0) : M × N) + (0, x.2) = x) ▸ Submodule.add_mem (UJ (h := h) I (cone f)) e1 e2
    exact Prod.ext (add_zero _) (zero_add _)

noncomputable def GcE {M N : Mdl h} (f : Cl M N) : UJ (h := h) I (cone f) ≃ₗ[Aᵐᵒᵖ] (UJ I M × UJ I N) where
  toFun x := (⟨(x.1 : M × N).1, ((UJ_cone I f x.1).1 x.2).1⟩, ⟨(x.1 : M × N).2, ((UJ_cone I f x.1).1 x.2).2⟩)
  invFun y := ⟨((y.1.1, y.2.1) : M × N), (UJ_cone I f (y.1.1, y.2.1)).2 ⟨y.1.2, y.2.2⟩⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv y := rfl

/-- `Cone(f) J = Cone(f | M J)` -/
noncomputable def Gcone {M N : Mdl h} (f : Cl M N) : Ci (h := h) (GM (h := h) I (cone f)) (cone (Gc I f)) :=
  closedIsoOf (M := GM (h := h) I (cone f)) (N := cone (Gc I f)) (GcE I f)
    (fun p x => by
      rw [cone_grading]
      show x.1 ∈ (cone f).grading p ↔ _
      rw [cone_grading]; exact Iff.rfl)
    (fun x => by
      refine (cone_differential_apply (Gc I f) (GcE I f x)).trans ?_
      have h1 := cone_differential_apply f (x.1 : M × N)
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact (congrArg Prod.fst h1).symm
      · refine Eq.trans ?_ (congrArg Prod.snd h1).symm
        exact congrArg (· + N.differential (x.1 : M × N).2) (Gc_apply I f _))

theorem Gcone_1 {M N : Mdl h} (f : Cl M N) (x : UJ (h := h) I (cone f)) : ((closedHom (Gcone I f).hom x : UJ I M × UJ I N).1).1 = (x.1 : M × N).1 :=
  congrArg (fun y : UJ I M × UJ I N => y.1.1) (LinearMap.congr_fun (closedHom_closedIsoOf_hom (M := GM (h := h) I (cone f)) (N := cone (Gc I f)) (GcE I f) _ _) x)

theorem Gcone_2 {M N : Mdl h} (f : Cl M N) (x : UJ (h := h) I (cone f)) : ((closedHom (Gcone I f).hom x : UJ I M × UJ I N).2).1 = (x.1 : M × N).2 :=
  congrArg (fun y : UJ I M × UJ I N => y.2.1) (LinearMap.congr_fun (closedHom_closedIsoOf_hom (M := GM (h := h) I (cone f)) (N := cone (Gc I f)) (GcE I f) _ _) x)

theorem tri_2 {M N : Mdl h} (f : Cl M N) : Hm (Gc (h := h) I (M := N) (N := cone f) (coneInclusion f)) ≫ Hm (Gcone I f).hom = Hm (coneInclusion (Gc I f)) := by
  refine (Hm_comp _ _).symm.trans (Hm_ext fun x => ?_)
  have h1 := LinearMap.congr_fun (closedHom_comp (Gc (h := h) I (M := N) (N := cone f) (coneInclusion f)) (Gcone I f).hom) x
  have h2 := Gc_apply (h := h) I (M := N) (N := cone f) (coneInclusion f) x
  have h3 : (closedHom (coneInclusion f) x.1 : M × N) = (0, x.1) := LinearMap.congr_fun (closedHom_coneInclusion f) x.1
  have h4 : (closedHom (coneInclusion (Gc I f)) x : UJ I M × UJ I N) = (0, x) := LinearMap.congr_fun (closedHom_coneInclusion (Gc I f)) x
  refine h1.trans (Eq.trans ?_ h4.symm)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (Gcone_1 I f _).trans (congrArg Prod.fst (h2.trans h3))
  · exact (Gcone_2 I f _).trans (congrArg Prod.snd (h2.trans h3))

theorem tri_3 {M N : Mdl h} (f : Cl M N) : Hm (Gc (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f)) ≫ Hm (Gs I M 1).hom = Hm (Gcone I f).hom ≫ Hm (coneProjection (Gc I f)) := by
  refine (Hm_comp _ _).symm.trans ((Hm_ext fun x => ?_).trans (Hm_comp _ _))
  have h1 := LinearMap.congr_fun (closedHom_comp (Gc (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f)) (Gs I M 1).hom) x
  have h2 := Gc_apply (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f) x
  have h3 : closedHom (coneProjection f) x.1 = (x.1 : M × N).1 := LinearMap.congr_fun (closedHom_coneProjection f) x.1
  have h4 := LinearMap.congr_fun (closedHom_comp (Gcone I f).hom (coneProjection (Gc I f))) x
  have h5 := LinearMap.congr_fun (closedHom_coneProjection (Gc I f)) (closedHom (Gcone I f).hom x)
  refine h1.trans (Eq.trans ?_ (h4.trans h5).symm)
  exact Subtype.ext ((Gs_hom I M 1 _).trans ((h2.trans h3).trans (Gcone_1 I f x).symm))

/-- the image of the cone triangle, written out -/
noncomputable def GT {M N : Mdl h} (f : Cl M N) : Triangle (Ho h) :=
  Triangle.mk (X := Hof (GM I M)) (Y := Hof (GM I N)) (Z := Hof (GM (h := h) I (cone f))) (Hm (Gc I f)) (Hm (Gc (h := h) I (M := N) (N := cone f) (coneInclusion f)))
    (-(Hm (Gc (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f)) ≫ Hm (Gs I M 1).hom))

theorem tri_4 {M N : Mdl h} (f : Cl M N) : (GF h I).map (-(Hm (M := cone f) (N := M.shift 1) (coneProjection f))) ≫ (GsIso I 1).hom.app (Hof M) =
    -(Hm (Gc (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f)) ≫ Hm (Gs I M 1).hom) := by
  refine (congrArg (· ≫ (GsIso I 1).hom.app (Hof M)) (Functor.map_neg (GF h I))).trans ((Preadditive.neg_comp _ _).trans ?_)
  exact congrArg (fun t => -(t ≫ Hm (Gs I M 1).hom)) (GF_map (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f))

theorem GT_eq {M N : Mdl h} (f : Cl M N) : (GF h I).mapTriangle.obj (coneTriangle f) = GT I f := by
  have h1 : (GF h I).map (Hm f) = Hm (Gc I f) := GF_map I f
  have h2 : (GF h I).map (Hm (M := N) (N := cone f) (coneInclusion f)) = Hm (Gc (h := h) I (M := N) (N := cone f) (coneInclusion f)) := GF_map (h := h) I (M := N) (N := cone f) (coneInclusion f)
  have h3 := tri_4 I f
  show Triangle.mk ((GF h I).map (Hm f)) ((GF h I).map (Hm (M := N) (N := cone f) (coneInclusion f))) ((GF h I).map (-(Hm (M := cone f) (N := M.shift 1) (coneProjection f))) ≫ (GsIso I 1).hom.app (Hof M)) = _
  rw [h1, h2, h3]
  rfl

theorem tri_5 {M N : Mdl h} (f : Cl M N) : -(Hm (Gc (h := h) I (M := cone f) (N := M.shift 1) (coneProjection f)) ≫ Hm (Gs I M 1).hom) = Hm (Gcone I f).hom ≫ (-(Hm (coneProjection (Gc I f)))) :=
  (congrArg (fun t => -t) (tri_3 I f)).trans (Preadditive.comp_neg _ _).symm

/-- the image of a cone triangle is a cone triangle -/
noncomputable def GtriIso {M N : Mdl h} (f : Cl M N) : GT I f ≅ coneTriangle (Gc I f) := by
  refine Triangle.isoMk (GT I f) (coneTriangle (Gc I f)) (Iso.refl (Hof (GM I M))) (Iso.refl (Hof (GM I N))) ((dgClosedToHomotopy ℂ).mapIso (Gcone I f)) ?_ ?_ ?_
  · exact (Category.comp_id (Hm (Gc I f))).trans (Category.id_comp (Hm (Gc I f))).symm
  · exact (tri_2 I f).trans (Category.id_comp (Hm (coneInclusion (Gc I f)))).symm
  · refine (congrArg ((GT I f).mor₃ ≫ ·) ((shiftFunctor (Ho h) (1 : ℤ)).map_id (Hof (GM I M)))).trans ((Category.comp_id (GT I f).mor₃).trans ?_)
    exact tri_5 I f

instance : (GF h I).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨M, N, f, ⟨e⟩⟩ := (mem_distTriang_iff_nonempty_iso_coneTriangle T).1 hT
    exact isomorphic_distinguished _ (coneTriangle_distinguished (Gc I f)) _ ((GF h I).mapTriangle.mapIso e ≪≫ eqToIso (GT_eq I f) ≪≫ GtriIso I f)

end Gen

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the two-sided dg ideal `J = ker ε_i` of `Γ` -/
noncomputable def JI (i : Q) : DGI (Gr Q) (dG Q) where
  J := LinearMap.ker (eps i).toLinearMap
  left a x hx := by
    have h1 : eps i x = 0 := hx
    show eps i (a * x) = 0
    rw [map_mul, h1, mul_zero]
  right a x hx := by
    have h1 : eps i x = 0 := hx
    show eps i (x * a) = 0
    rw [map_mul, h1, zero_mul]
  hom p x hx := eps_dec i p hx
  dm x hx := eps_d i x

theorem mem_JI (i : Q) (a : Gm Q) : a ∈ (JI i).J ↔ eps i a = 0 := Iff.rfl

/-- the inverse twist at the node `i` on the homotopy category: `M ↦ M J` -/
noncomputable abbrev GI (i : Q) : Ho (gam Q) ⥤ Ho (gam Q) := GF (gam Q) (JI i)

/-- the elements of step 9: `x` of degree -1 with `x e_i = x` and `dx ∈ M J` -/
def BX (i : Q) (M : Mdl (gam Q)) (x : M) : Prop := x ∈ M.grading (-1) ∧ op (ei i) • x = x ∧ M.differential x ∈ UJ (JI i) M

/-- the map `β(x) : S_i → M J`, `(w, u) ↦ x w + dx u`, as a statement on the values -/
def IsBet (i : Q) (M : Mdl (gam Q)) (x : M) (g : Cl (Sm i) (GM (JI i) M)) : Prop :=
  ∀ (w : Im i) (u : Pm i), (closedHom g ((w, u) : Im i × Pm i)).1 = op w.1 • x + op u.1 • M.differential x

/-- step 9 (a): `β` is onto, up to homotopy -/
def BetOnto (i : Q) (M : Mdl (gam Q)) : Prop := ∀ g : Hof (Sm i) ⟶ Hof (GM (JI i) M), ∃ (x : M) (b : Cl (Sm i) (GM (JI i) M)), BX i M x ∧ IsBet i M x b ∧ Hm b = g

/-- step 9 (a): `β(x)` exists, and it is homotopic to 0 if and only if `x ∈ M J + dM` -/
def BetKer (i : Q) (M : Mdl (gam Q)) : Prop := ∀ x : M, BX i M x → ∃ b : Cl (Sm i) (GM (JI i) M), IsBet i M x b ∧ (Hm b = 0 ↔ ∃ a ∈ UJ (JI i) M, ∃ y, x = a + M.differential y)

/-- the functor `M ↦ M J` is bijective on the maps `P_j → F[n]`, for all `n` -/
def FFP (i j : Q) (F : Ho (gam Q)) : Prop := ∀ n : ℤ, Function.Bijective fun f : Hof (Pm j) ⟶ F⟦n⟧ => (GI i).map f

/-- KEY (steps 2, 3, 4) -/
def KEYS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ j k : Q, FFP i j (Hof (Sm k))

/-- step 9 (a), from the bijectivity on `P_i` -/
def BASIS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ M : Mdl (gam Q), FFP i i (Hof M) → BetOnto i M ∧ BetKer i M

/-- generation from the `S_k` (GEN, step 5) -/
def GENS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ P : ObjectProperty (Ho (gam Q)), P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ k, P (Hof (Sm k))) → ∀ E : DQ Q, P E.obj

/-- a triangulated class with all `P_k` has all `S_k` (CELL, step 5) -/
def CELLS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ P : ObjectProperty (Ho (gam Q)), P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ k, P (Hof (Pm k))) → ∀ k, P (Hof (Sm k))

/-- step 6: `G` keeps `D` -/
def STAB (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ E : DQ Q, (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj E.obj)

/-- step 7: `G` is fully faithful on `D` -/
def FFD (i : Q) : Prop := ∀ E F : DQ Q, Function.Bijective fun f : E.obj ⟶ F.obj => (GI i).map f

/-- step 8: `G` is essentially surjective on `D`, if it is fully faithful there -/
def ESS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → FFD i → ∀ E : DQ Q, ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ E.obj)

end Quiver

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Inv

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 6 at the node `i`: `G` keeps `D` -/
def StabAt (i : Q) : Prop := ∀ E : DQ Q, (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj E.obj)

/-- step 8 at the node `i`: `G` is essentially surjective on `D` -/
def EssAt (i : Q) : Prop := ∀ E : DQ Q, ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ E.obj)

/-- the inverse twist on `D` -/
noncomputable def GD (i : Q) (hS : StabAt i) : DQ Q ⥤ DQ Q := (FinCoh (gam Q) ⊓ KProj (gam Q)).lift ((FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) hS

instance (i : Q) (hS : StabAt i) : (GD i hS).Additive where
  map_add {E F f g} := ObjectProperty.hom_ext _ ((GI i).map_add (f := f.hom) (g := g.hom))

instance (i : Q) (hS : StabAt i) : (GD i hS).Linear ℂ where
  map_smul f r := ObjectProperty.hom_ext _ (Functor.map_smul (GI i) r f.hom)

noncomputable instance (i : Q) (hS : StabAt i) : (GD i hS).CommShift ℤ :=
  ObjectProperty.commShiftLift (P := FinCoh (gam Q) ⊓ KProj (gam Q)) (F := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) (hF := hS) (A := ℤ)

instance (i : Q) (hS : StabAt i) : (GD i hS).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (P := FinCoh (gam Q) ⊓ KProj (gam Q)) (F := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) (hF := hS)

theorem GD_equiv (i : Q) (hS : StabAt i) (hF : FFD i) (hE : EssAt i) : (GD i hS).IsEquivalence where
  faithful := ⟨fun {E F f g} e => ObjectProperty.hom_ext _ ((hF E F).1 (congrArg (fun t => t.hom) e))⟩
  full := ⟨fun {E F} g => by
    obtain ⟨f, hf⟩ := (hF E F).2 g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun E => by
    obtain ⟨E', ⟨e⟩⟩ := hE E
    exact ⟨E', ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end Inv

end TWIST

end
