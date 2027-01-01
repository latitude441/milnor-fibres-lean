/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AcyclicOfFinrank
public import Library.MilnorTools.ChiDSimple
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# Vanishing of products of degree one, and the Euler form on the heart

HAND PROOF. The file is on the Ginzburg algebra of a finite quiver without loops. It proves `k3d_of` and `k3c_of`.
(1) In a triangle a map extends, or lifts, when one product is 0 (`ext_of_zero`, `lift_of_zero`). So the property that all products A → F[1] → N[2] are 0 passes to extensions. This does not need the octahedral axiom.
(2) A map from the projective object P_i to N is 0 if H⁰(N) = 0 (`P_zero`). A composition I_i → E → N is 0 if H⁻¹(E) = H⁰(N) = H⁻²(N) = 0 (`I_comp`). This is a check of the values at the arrows, the opposite arrows and the loops, by cases. So each product S_i → E[1] → N[2] is 0 (`S_zero`).
(3) An extension of simple objects has its cohomology in degree 0 (`deg0_hrt`). With (1) and (2), all products of degree one on the heart are 0 (`hrt_zero`). This gives the two surjectivity clauses of `k3d_of`.
(4) Let `chh` be dim Hom(E, F) − dim Hom(E, F[1]) on the heart. The count of dimensions in an exact sequence of six terms (`six`), with (3) at its end, shows that it is additive in both variables (`chh_left`, `chh_right`). By induction over extensions it is the bilinear form Σ x_i y_i − Σ q_ij x_i y_j (`ringel`). `k3c_of` is this formula with q_ij the number of arrows from j to i.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace RINGEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

section Abs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- a map `y` from the first object of a triangle extends to the second one if `x ≫ y[1] = 0` for the third map `x` -/
theorem ext_of_zero {F X A N : C} {j : F ⟶ X} {p : X ⟶ A} {x : A ⟶ F⟦(1:ℤ)⟧} (t : Triangle.mk j p x ∈ distTriang C) (y : F ⟶ N) (h : x ≫ y⟦(1:ℤ)⟧' = 0) : ∃ y' : X ⟶ N, y = j ≫ y' := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ t) (y⟦(1:ℤ)⟧') h
  change X⟦(1:ℤ)⟧ ⟶ N⟦(1:ℤ)⟧ at g
  change y⟦(1:ℤ)⟧' = (-j⟦(1:ℤ)⟧') ≫ g at hg
  obtain ⟨g', rfl⟩ := (shiftFunctor C (1:ℤ)).map_surjective g
  refine ⟨-g', (shiftFunctor C (1:ℤ)).map_injective ?_⟩
  rw [hg]
  show (-j⟦(1:ℤ)⟧') ≫ g'⟦(1:ℤ)⟧' = (j ≫ (-g'))⟦(1:ℤ)⟧'
  rw [Preadditive.comp_neg, Functor.map_neg, Functor.map_comp, Preadditive.neg_comp]

/-- a map `u : N → A[1]` lifts to `X[1]` if `u ≫ x[1] = 0` for the third map `x : A → F[1]` -/
theorem lift_of_zero {F X A N : C} {j : F ⟶ X} {p : X ⟶ A} {x : A ⟶ F⟦(1:ℤ)⟧} (t : Triangle.mk j p x ∈ distTriang C) (u : N ⟶ A⟦(1:ℤ)⟧) (h : u ≫ x⟦(1:ℤ)⟧' = 0) : ∃ u' : N ⟶ X⟦(1:ℤ)⟧, u = u' ≫ p⟦(1:ℤ)⟧' := by
  have t3 := rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ t))
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ t3 u (by
    show u ≫ (-x⟦(1:ℤ)⟧') = 0
    rw [Preadditive.comp_neg, h, neg_zero])
  change N ⟶ X⟦(1:ℤ)⟧ at g
  change u = g ≫ (-p⟦(1:ℤ)⟧') at hg
  refine ⟨-g, hg.trans ?_⟩
  rw [Preadditive.comp_neg, Preadditive.neg_comp]

/-- `x ≫ y[1] = 0` for all `x : A → F[1]`, `y : F → N[1]` with `F`, `N` in the class `U` -/
def Zc (U : C → Prop) (A : C) : Prop := ∀ F N : C, U F → U N → ∀ (x : A ⟶ F⟦(1:ℤ)⟧) (y : F ⟶ N⟦(1:ℤ)⟧), x ≫ y⟦(1:ℤ)⟧' = 0

variable {U : C → Prop}

theorem Zc.iso {A A' : C} (h : Zc U A) (e : A' ≅ A) : Zc U A' := fun F N hF hN x y => by
  have h1 := h F N hF hN (e.inv ≫ x) y
  rw [Category.assoc] at h1
  rw [← e.hom_inv_id_assoc (x ≫ y⟦(1:ℤ)⟧'), h1, comp_zero]

theorem Zc.zero {A : C} (h : IsZero A) : Zc U A := fun _ _ _ _ _ _ => h.eq_of_src _ _

/-- **the property `Zc U` goes to extensions**, for a class `U` that is closed under extensions. (No octahedral axiom.) -/
theorem Zc.ext (hU : ∀ (A E D : C) (f : A ⟶ E) (g : E ⟶ D) (h : D ⟶ A⟦(1:ℤ)⟧), Triangle.mk f g h ∈ distTriang C → U A → U D → U E)
    {A' A A'' : C} {a : A' ⟶ A} {b : A ⟶ A''} {c : A'' ⟶ A'⟦(1:ℤ)⟧} (t : Triangle.mk a b c ∈ distTriang C) (hA : U A') (h1 : Zc U A') (h2 : Zc U A'') : Zc U A := by
  intro F N hF hN x y
  obtain ⟨X, j, p, hX⟩ := distinguished_cocone_triangle₂ (a ≫ x)
  obtain ⟨y', rfl⟩ := ext_of_zero hX y (h1 F N hF hN (a ≫ x) y)
  have h3 : a ≫ x ≫ j⟦(1:ℤ)⟧' = 0 := by
    rw [← Category.assoc]; exact comp_distTriang_mor_zero₃₁ _ hX
  obtain ⟨x', hx'⟩ := Triangle.yoneda_exact₂ _ t (x ≫ j⟦(1:ℤ)⟧') h3
  have hx2 : x ≫ j⟦(1:ℤ)⟧' = b ≫ x' := hx'
  rw [Functor.map_comp, ← Category.assoc, hx2, Category.assoc, h2 X N (hU _ _ _ _ _ _ hX hF hA) hN x' y', comp_zero]

/-- the first surjectivity clause -/
theorem onto_left {F' F F'' N : C} {f : F' ⟶ F} {g : F ⟶ F''} {h : F'' ⟶ F'⟦(1:ℤ)⟧} (t : Triangle.mk f g h ∈ distTriang C) (hZ : Zc U F'') (h1 : U F') (hN : U N) (y : F' ⟶ N⟦(1:ℤ)⟧) :
    ∃ y' : F ⟶ N⟦(1:ℤ)⟧, f ≫ y' = y :=
  (ext_of_zero t y (hZ F' N h1 hN h y)).imp fun _ => Eq.symm

/-- the second surjectivity clause -/
theorem onto_right {F' F F'' N : C} {f : F' ⟶ F} {g : F ⟶ F''} {h : F'' ⟶ F'⟦(1:ℤ)⟧} (t : Triangle.mk f g h ∈ distTriang C) (hZ : Zc U N) (h1 : U F') (h3 : U F'') (u : N ⟶ F''⟦(1:ℤ)⟧) :
    ∃ u' : N ⟶ F⟦(1:ℤ)⟧, u' ≫ g⟦(1:ℤ)⟧' = u :=
  (lift_of_zero t u (hZ F'' F' h3 h1 u h)).imp fun _ => Eq.symm

end Abs

section Six

variable {V₁ V₂ V₃ V₄ V₅ V₆ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄] [AddCommGroup V₅] [Module ℂ V₅] [AddCommGroup V₆] [Module ℂ V₆]
  [Module.Finite ℂ V₁] [Module.Finite ℂ V₂] [Module.Finite ℂ V₃] [Module.Finite ℂ V₄] [Module.Finite ℂ V₅]

/-- the dimensions in an exact sequence `0 → V₁ → V₂ → V₃ → V₄ → V₅ → V₆ → 0` -/
theorem six (f₁ : V₁ →ₗ[ℂ] V₂) (f₂ : V₂ →ₗ[ℂ] V₃) (f₃ : V₃ →ₗ[ℂ] V₄) (f₄ : V₄ →ₗ[ℂ] V₅) (f₅ : V₅ →ₗ[ℂ] V₆) (h1 : LinearMap.ker f₁ = ⊥) (h2 : LinearMap.range f₁ = LinearMap.ker f₂)
    (h3 : LinearMap.range f₂ = LinearMap.ker f₃) (h4 : LinearMap.range f₃ = LinearMap.ker f₄) (h5 : LinearMap.range f₄ = LinearMap.ker f₅) (h6 : LinearMap.range f₅ = ⊤) :
    ((Module.finrank ℂ V₂ : ℤ) - Module.finrank ℂ V₅) = ((Module.finrank ℂ V₁ : ℤ) - Module.finrank ℂ V₄) + ((Module.finrank ℂ V₃ : ℤ) - Module.finrank ℂ V₆) := by
  have e1 := f₁.finrank_range_add_finrank_ker
  have e2 := f₂.finrank_range_add_finrank_ker
  have e3 := f₃.finrank_range_add_finrank_ker
  have e4 := f₄.finrank_range_add_finrank_ker
  have e5 := f₅.finrank_range_add_finrank_ker
  rw [h1, finrank_bot] at e1
  rw [← h2] at e2
  rw [← h3] at e3
  rw [← h4] at e4
  rw [← h5, h6, finrank_top] at e5
  omega

end Six

section Lin

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- `dim Hom(E, F) - dim Hom(E, F[1])` -/
noncomputable def chh (E F : C) : ℤ := (Module.finrank ℂ (E ⟶ F) : ℤ) - Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧)

/-- both spaces `Hom(E, F)`, `Hom(E, F[1])` are finite-dimensional, and `Hom(E, F[-1]) = 0` -/
def Hf (E F : C) : Prop := Module.Finite ℂ (E ⟶ F) ∧ Module.Finite ℂ (E ⟶ F⟦(1:ℤ)⟧) ∧ ∀ f : E ⟶ F⟦(-1:ℤ)⟧, f = 0

/-- additivity in the second variable -/
theorem chh_right {F' F F'' N : C} {f : F' ⟶ F} {g : F ⟶ F''} {h : F'' ⟶ F'⟦(1:ℤ)⟧} (t : Triangle.mk f g h ∈ distTriang C) (h1 : Hf N F') (h2 : Hf N F) (h3 : Hf N F'')
    (hs : ∀ u : N ⟶ F''⟦(1:ℤ)⟧, ∃ u' : N ⟶ F⟦(1:ℤ)⟧, u' ≫ g⟦(1:ℤ)⟧' = u) : chh N F = chh N F' + chh N F'' := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  obtain ⟨a3, b3, c3⟩ := h3
  have r2 := rot_of_distTriang _ (rot_of_distTriang _ t)
  have r3 := rot_of_distTriang _ r2
  refine six (Linear.rightComp ℂ N f) (Linear.rightComp ℂ N g) (Linear.rightComp ℂ N h) (Linear.rightComp ℂ N (f⟦(1:ℤ)⟧')) (Linear.rightComp ℂ N (g⟦(1:ℤ)⟧')) ?_ ?_ ?_ ?_ ?_ ?_
  · refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have hu' : u ≫ f = 0 := hu
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ t) u hu'
    have : w = 0 := c3 w
    rw [hw, this]; exact zero_comp
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show (w ≫ f) ≫ g = 0
      rw [Category.assoc, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ t, comp_zero]
    · intro hu
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ t u hu
      exact ⟨w, hw.symm⟩
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show (w ≫ g) ≫ h = 0
      rw [Category.assoc, show g ≫ h = 0 from comp_distTriang_mor_zero₂₃ _ t, comp_zero]
    · intro hu
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₃ _ t u hu
      exact ⟨w, hw.symm⟩
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show (w ≫ h) ≫ f⟦(1:ℤ)⟧' = 0
      rw [Category.assoc, show h ≫ f⟦(1:ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ t, comp_zero]
    · intro hu
      have hu' : u ≫ f⟦(1:ℤ)⟧' = 0 := hu
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ r2 u (by
        show u ≫ (-f⟦(1:ℤ)⟧') = 0
        rw [Preadditive.comp_neg, hu', neg_zero])
      exact ⟨w, hw.symm⟩
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show (w ≫ f⟦(1:ℤ)⟧') ≫ g⟦(1:ℤ)⟧' = 0
      rw [Category.assoc, ← Functor.map_comp, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ t, Functor.map_zero, comp_zero]
    · intro hu
      have hu' : u ≫ g⟦(1:ℤ)⟧' = 0 := hu
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ r3 u (by
        show u ≫ (-g⟦(1:ℤ)⟧') = 0
        rw [Preadditive.comp_neg, hu', neg_zero])
      change N ⟶ F'⟦(1:ℤ)⟧ at w
      change u = w ≫ (-f⟦(1:ℤ)⟧') at hw
      refine ⟨-w, ?_⟩
      rw [hw]
      show (-w) ≫ f⟦(1:ℤ)⟧' = w ≫ (-f⟦(1:ℤ)⟧')
      rw [Preadditive.comp_neg, Preadditive.neg_comp]
  · exact LinearMap.range_eq_top.2 fun u => hs u

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- additivity in the first variable -/
theorem chh_left {E' E E'' N : C} {f : E' ⟶ E} {g : E ⟶ E''} {h : E'' ⟶ E'⟦(1:ℤ)⟧} (t : Triangle.mk f g h ∈ distTriang C) (h1 : Hf E' N) (h2 : Hf E N) (h3 : Hf E'' N)
    (hs : ∀ y : E' ⟶ N⟦(1:ℤ)⟧, ∃ y' : E ⟶ N⟦(1:ℤ)⟧, f ≫ y' = y) : chh E N = chh E' N + chh E'' N := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  obtain ⟨a3, b3, c3⟩ := h3
  let δ : (E' ⟶ N) →ₗ[ℂ] (E'' ⟶ N⟦(1:ℤ)⟧) :=
    { toFun := fun u => h ≫ u⟦(1:ℤ)⟧'
      map_add' := fun u w => by rw [Functor.map_add, Preadditive.comp_add]
      map_smul' := fun c u => by rw [Functor.map_smul, Linear.comp_smul, RingHom.id_apply] }
  have key := six (Linear.leftComp ℂ N g) (Linear.leftComp ℂ N f) δ (Linear.leftComp ℂ (N⟦(1:ℤ)⟧) g) (Linear.leftComp ℂ (N⟦(1:ℤ)⟧) f) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold chh; omega
  · refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have hu' : g ≫ u = 0 := hu
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ t u hu'
    have h0 : w = 0 := by
      refine (shiftFunctor C (-1:ℤ)).map_injective ?_
      rw [Functor.map_zero]
      have h1 := c1 (((shiftFunctorCompIsoId C (1:ℤ) (-1) (by norm_num)).inv.app E') ≫ w⟦(-1:ℤ)⟧')
      exact (cancel_epi _).1 (h1.trans comp_zero.symm)
    rw [hw, h0, comp_zero]
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show f ≫ g ≫ w = 0
      rw [← Category.assoc, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ t, zero_comp]
    · intro hu
      obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ t u hu
      exact ⟨w, hw.symm⟩
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show h ≫ (f ≫ w)⟦(1:ℤ)⟧' = 0
      rw [Functor.map_comp, ← Category.assoc, show h ≫ f⟦(1:ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ t, zero_comp]
    · intro hu
      obtain ⟨w, hw⟩ := ext_of_zero t u hu
      exact ⟨w, hw.symm⟩
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show g ≫ h ≫ w⟦(1:ℤ)⟧' = 0
      rw [← Category.assoc, show g ≫ h = 0 from comp_distTriang_mor_zero₂₃ _ t, zero_comp]
    · intro hu
      obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ t u hu
      obtain ⟨w', rfl⟩ := (shiftFunctor C (1:ℤ)).map_surjective w
      exact ⟨w', hw.symm⟩
  · ext u
    constructor
    · rintro ⟨w, rfl⟩
      show f ≫ g ≫ w = 0
      rw [← Category.assoc, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ t, zero_comp]
    · intro hu
      obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ t u hu
      exact ⟨w, hw.symm⟩
  · exact LinearMap.range_eq_top.2 fun u => hs u

end Lin

end RINGEL

end

section

namespace RINGEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- `H^p(M) = 0`: each cocycle of degree `p` is a boundary -/
def Cz (M : Mdl (gam Q)) (p : ℤ) : Prop := ∀ z ∈ M.grading p, M.differential z = 0 → ∃ y, M.differential y = z

theorem deg_ne : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), dG Q (ofArrow e) ≠ 0 → ginzburgThreeDegree (Q := Q) e = -2
  | _, _, .double a, h => absurd (d_double a) h
  | _, _, .loop v, _ => ginzburgThreeDegree_loop v

/-- the generator `e_i` of `P_i` -/
noncomputable def ge (i : Q) : Pm i := ⟨ei i, ei_mul i⟩

theorem ge_d (i : Q) : (Pm i).differential (ge i) = 0 := Subtype.ext (d_ei i)

theorem ge_mem (i : Q) : ge i ∈ (Pm i).grading 0 := ei_mem i

/-- the graded map `P_i → N`, `x ↦ m x` -/
noncomputable def mulL (i : Q) {N : Mdl (gam Q)} (m : N) : Pm i →ₗ[(Gm Q)ᵐᵒᵖ] N where
  toFun x := op x.1 • m
  map_add' x y := by
    show op (x.1 + y.1) • m = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' c x := by
    show op (x.1 * c.unop) • m = c • op x.1 • m
    rw [op_mul, op_unop, mul_smul]

/-- if `H^0(N) = 0`, each map `P_i → N` is 0 in the homotopy category -/
theorem P_zero (i : Q) {N : Mdl (gam Q)} (hN : Cz N 0) (f : Cl (Pm i) N) : Hm f = 0 := by
  refine (hm_zero_iff f).2 ?_
  obtain ⟨y, hy⟩ := hN (closedHom f (ge i)) (closedHom_mem f (ge_mem i)) ((differential_closedHom f _).trans (by rw [ge_d, map_zero]))
  obtain ⟨m, hm, hm'⟩ := hom_bnd N (p := 0) (q := -1) (by norm_num) (closedHom_mem f (ge_mem i)) hy
  refine ⟨⟨mulL i m, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => act_mem N rfl (show x.1 ∈ Gr Q p from hx) hm)⟩, fun x => ?_⟩
  have h1 : x = op x.1 • ge i := Subtype.ext (show x.1 = ei i * x.1 from x.2.symm)
  have h2 : closedHom f x = op x.1 • N.differential m := by
    conv_lhs => rw [h1]
    rw [map_smul, hm']
  rw [h2]
  show _ = N.differential (op x.1 • m) + op (dG Q x.1) • m
  rw [N.isCurvedDGRightModule.leibniz hm, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]; abel

/-- if each map `P_j → N` is 0 in the homotopy category, for all nodes `j`, then `H^0(N) = 0` -/
theorem cz_of_P {N : Mdl (gam Q)} (h : ∀ (j : Q) (f : Cl (Pm j) N), Hm f = 0) : Cz N 0 := by
  intro z hz hd
  have key : ∀ j : Q, ∃ y, N.differential y = op (ei j) • z := fun j => by
    let f : Cl (Pm j) N := closedHomOf (M := Pm j) (N := N) (mulL j z) (fun p x hx => act_mem N (add_zero p) (show x.1 ∈ Gr Q p from hx) hz) fun x => by
      show N.differential (op x.1 • z) = op (dG Q x.1) • z
      rw [N.isCurvedDGRightModule.leibniz hz, hd, smul_zero, Int.negOnePow_zero, one_smul]
      simp
    obtain ⟨k, hk⟩ := (hm_zero_iff f).1 (h j f)
    refine ⟨k.1 (ge j), ?_⟩
    have h1 := hk (ge j)
    rw [ge_d, map_zero, add_zero] at h1
    rw [← h1]
    exact (LinearMap.congr_fun (closedHom_closedHomOf (M := Pm j) (N := N) _ _ _) (ge j))
  choose y hy using key
  refine ⟨∑ j, y j, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, ← Finset.sum_smul, ← Finset.op_sum, ← sum_ei, op_one, one_smul]

set_option maxHeartbeats 1000000 in
/-- **the obstruction to a homotopy on `I_i`**: a closed map `f : I_i → N` is homotopic to 0 if its values at the arrows `e` with `d e = 0` are boundaries and `H^{-2}(N) = 0`.
(The text of `SIMPLES.kproj_I`, with the acyclicity of `N` only where it is used.) -/
theorem I_zero (i : Q) {N : Mdl (gam Q)} (f : Cl (Im i) N) (hv : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), dG Q (ofArrow e) = 0 → ∃ y, N.differential y = closedHom f (xe i e)) (hN : Cz N (-2)) : Hm f = 0 := by
  refine (hm_zero_iff f).2 ?_
  have hxd {j k : GinzburgQuiver Q} (e : j ⟶ k) : ((Im i).differential (xe i e)).1 = ei i * dG Q (ofArrow e) := d_ei_mul i _
  have hxg {j k : GinzburgQuiver Q} (e : j ⟶ k) : xe i e ∈ (Im i).grading (ginzburgThreeDegree (Q := Q) e) := by
    have := SetLike.mul_mem_graded (ei_mem i) (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e)
    rwa [zero_add] at this
  have hfe {j k : GinzburgQuiver Q} (e : j ⟶ k) : op (ei (Q := Q) j) • closedHom f (xe i e) = closedHom f (xe i e) := by
    rw [← map_smul]
    exact congrArg _ (Subtype.ext ((mul_assoc _ _ _).trans (congrArg (ei i * ·) (arrow_r e))))
  have hKe {j k : GinzburgQuiver Q} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (e : j ⟶ k) : N.differential (Kf n (ofArrow e)) = op (ei (Q := Q) j) • N.differential (n j k e) := by
    have h2 := Kf_arrow n e 1
    rw [mul_one, mul_one] at h2
    rw [h2]; exact N.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei (Q := Q) j)
  have s1 : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), ∃ m ∈ N.grading (ginzburgThreeDegree (Q := Q) e - 1), dG Q (ofArrow e) = 0 → N.differential m = closedHom f (xe i e) := fun j k e => by
    by_cases he : dG Q (ofArrow e) = 0
    · obtain ⟨y, hy⟩ := hv j k e he
      obtain ⟨m, hm, hm'⟩ := hom_bnd N (sub_add_cancel _ 1) (closedHom_mem f (hxg e)) hy
      exact ⟨m, hm, fun _ => hm'⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h he⟩
  choose n1 hn1 hd1 using s1
  let B1 := closedHomotopyBoundary (KI n1 hn1 i)
  have hB1 (x : Im i) : closedHom B1 x = N.differential (Kf n1 x.1) + Kf n1 ((Im i).differential x).1 := closedHom_closedHomotopyBoundary_apply _ x
  have hF1 (y : Im i) (hy : y.1 ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))) : closedHom f y - closedHom B1 y = 0 := by
    refine I_ext i (closedHom f - closedHom B1 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) ?_ y hy
    rintro _ ⟨j, k, e, rfl, he⟩
    refine ⟨(xe i e).2, ?_⟩
    show closedHom f (xe i e) - closedHom B1 (xe i e) = 0
    rw [hB1, hxd, he, mul_zero, map_zero, add_zero, ← hd1 j k e he, sub_eq_zero]
    by_cases hk : k = i
    · have h1 : (xe i e).1 = ofArrow e := arrow_l i e hk
      rw [h1, hKe, hd1 j k e he, hfe]
    · have h1 : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
      rw [hd1 j k e he, h1, map_zero]
      show 0 = N.differential (Kf n1 0)
      rw [map_zero, map_zero]
  have hdm {j k : GinzburgQuiver Q} (e : j ⟶ k) : ((Im i).differential (xe i e)).1 ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)) := by
    rw [(hxd e).trans (d_ei_mul i _).symm]
    by_cases hk : k = i
    · rw [arrow_l i e hk]; exact d_arrow_mem e
    · rw [arrow_l0 i e hk, map_zero]; exact Submodule.zero_mem _
  have s2 : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), ∃ m ∈ N.grading (ginzburgThreeDegree (Q := Q) e - 1), (dG Q (ofArrow e) = 0 → m = n1 j k e) ∧
      N.differential m = closedHom f (xe i e) - Kf n1 ((Im i).differential (xe i e)).1 := fun j k e => by
    by_cases he : dG Q (ofArrow e) = 0
    · exact ⟨n1 j k e, hn1 j k e, fun _ => rfl, by rw [hd1 j k e he, hxd, he, mul_zero, map_zero, sub_zero]⟩
    · have h0 : N.differential (closedHom f (xe i e) - Kf n1 ((Im i).differential (xe i e)).1) = 0 := by
        have h1 := hF1 _ (hdm e)
        rw [hB1, sub_eq_zero, sq0] at h1
        rw [map_sub, sub_eq_zero]
        refine (differential_closedHom f _).trans (h1.trans ?_)
        show _ + Kf n1 0 = _
        rw [map_zero, add_zero]
      have h2 : Kf n1 ((Im i).differential (xe i e)).1 ∈ N.grading (ginzburgThreeDegree (Q := Q) e) := by
        have := Kf_mem n1 hn1 (show ((Im i).differential (xe i e)).1 ∈ Gr Q _ from (Im i).isCurvedDGRightModule.isHomogeneous.map_mem (hxg e))
        rwa [add_neg_cancel_right] at this
      have h3 := Submodule.sub_mem _ (closedHom_mem f (hxg e)) h2
      obtain ⟨y, hy⟩ := hN _ (deg_ne e he ▸ h3) h0
      obtain ⟨m, hm, hm'⟩ := hom_bnd N (sub_add_cancel _ 1) h3 hy
      exact ⟨m, hm, fun h => absurd h he, hm'⟩
  choose n2 hn2 h21 hd2 using s2
  refine ⟨KI n2 hn2 i, fun x => ?_⟩
  let B2 := closedHomotopyBoundary (KI n2 hn2 i)
  have hB2 (x : Im i) : closedHom B2 x = N.differential (Kf n2 x.1) + Kf n2 ((Im i).differential x).1 := closedHom_closedHomotopyBoundary_apply _ x
  have hK (e : Gm Q) (he : e ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))) : Kf n2 e = Kf n1 e := by
    have := Kf_congr n1 h21 he 1
    rwa [mul_one] at this
  suffices closedHom f x - closedHom B2 x = 0 from (sub_eq_zero.1 this).trans (hB2 x)
  refine I_ext i (closedHom f - closedHom B2 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) ?_ x (IU_le i x.2)
  rintro _ ⟨j, k, e, rfl⟩
  refine ⟨(xe i e).2, ?_⟩
  show closedHom f (xe i e) - closedHom B2 (xe i e) = 0
  rw [hB2, hK _ (hdm e), sub_eq_zero]
  by_cases hk : k = i
  · have h1 : (xe i e).1 = ofArrow e := arrow_l i e hk
    have h2 : op (ei (Q := Q) j) • Kf n1 ((Im i).differential (xe i e)).1 = Kf n1 ((Im i).differential (xe i e)).1 := by
      rw [← Kf_smul n1 (IU_le i ((Im i).differential (xe i e)).2)]
      congr 1
      have h3 := (Im i).isCurvedDGRightModule.leibniz_of_map_eq_zero (xe i e) (d_ei (Q := Q) j)
      have h4 : op (ei (Q := Q) j) • xe i e = xe i e := Subtype.ext ((mul_assoc _ _ _).trans (congrArg (ei i * ·) (arrow_r e)))
      rw [h4] at h3
      exact (congrArg Subtype.val h3).symm
    rw [h1, hKe, hd2, smul_sub, hfe, h2, sub_add_cancel]
  · have h1 : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
    rw [h1, map_zero, map_zero]
    show 0 = N.differential (Kf n2 0) + Kf n1 0
    rw [map_zero, map_zero, map_zero, add_zero]

theorem xe_mem (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) {p : ℤ} (hp : ginzburgThreeDegree (Q := Q) e = p) : xe i e ∈ (Im i).grading p := by
  have := SetLike.mul_mem_graded (ei_mem i) (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e)
  rw [zero_add, hp] at this
  exact this

/-- the values of a product `I_i → E → N` at the arrows with `d e = 0` are boundaries -/
theorem I_val (i : Q) {E N : Mdl (gam Q)} (hE : Cz E (-1)) (h0 : Cz N 0) (h2 : Cz N (-2)) (g : Cl (Im i) E) (y : Cl E N) :
    ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), (∀ (M : Mdl (gam Q)) (f : Cl (Im i) M), M.differential (closedHom f (xe i e)) = 0) → ∃ w, N.differential w = closedHom (g ≫ y) (xe i e)
  | _, _, .double (.inl a), hc => h0 _ (closedHom_mem (g ≫ y) (xe_mem i _ (ginzburgThreeDegree_double_inl a))) (hc _ _)
  | _, _, .double (.inr a), hc => by
    obtain ⟨w, hw⟩ := hE _ (closedHom_mem g (xe_mem i _ (ginzburgThreeDegree_double_inr a))) (hc _ _)
    exact ⟨closedHom y w, by rw [differential_closedHom, hw, closedHom_comp]; rfl⟩
  | _, _, .loop v, hc => h2 _ (closedHom_mem (g ≫ y) (xe_mem i _ (ginzburgThreeDegree_loop v))) (hc _ _)

/-- **the product `I_i → E → N` is 0** if `H^{-1}(E) = 0`, `H^0(N) = 0` and `H^{-2}(N) = 0`. At the arrows `a` the value is a cocycle of `N` of degree 0; at the arrows `a*` it is the image of a cocycle of `E` of degree -1;
at the loops the obstruction is a cocycle of `N` of degree -2. -/
theorem I_comp (i : Q) {E N : Mdl (gam Q)} (hE : Cz E (-1)) (h0 : Cz N 0) (h2 : Cz N (-2)) (g : Cl (Im i) E) (y : Cl E N) : Hm (g ≫ y) = 0 :=
  I_zero i (g ≫ y) (fun j k e he => I_val i hE h0 h2 g y e fun M f => (differential_closedHom f _).trans (by
    rw [show (Im i).differential (xe i e) = 0 from Subtype.ext ((d_ei_mul i _).trans (by rw [he, mul_zero]; rfl)), map_zero])) h2

theorem cz_shift {M : Mdl (gam Q)} {n p q : ℤ} (h : p + n = q) : Cz (M.shift n) p ↔ Cz M q := by
  have hs (z : M) : z ∈ (M.shift n).grading p ↔ z ∈ M.grading q := by rw [shift_grading, h]
  constructor
  · intro hM z hz hd
    obtain ⟨y, hy⟩ := hM z ((hs z).2 hz) (by rw [shift_differential_apply, hd, smul_zero])
    exact ⟨_, (sgn M n y).symm.trans hy⟩
  · intro hM z hz hd
    obtain ⟨y, hy⟩ := hM z ((hs z).1 hz) (cyc_shift M n z hd)
    obtain ⟨y', hy'⟩ := bnd_shift M n y
    exact ⟨y', hy'.trans hy⟩

/-- **the product `S_i → E[1] → N[2]` is 0** in the homotopy category, if `H^{±1}(E) = 0` and `H^{±1}(N) = 0` -/
theorem S_zero (i : Q) {E N : Ho (gam Q)} (e1 : Cz E.obj 1) (e2 : Cz E.obj (-1)) (n1 : Cz N.obj 1) (n2 : Cz N.obj (-1)) (x : Hof (Sm i) ⟶ E⟦(1:ℤ)⟧) (y : E ⟶ N⟦(1:ℤ)⟧) : x ≫ y⟦(1:ℤ)⟧' = 0 := by
  have ht := coneTriangle_distinguished (incl i)
  have h1 : (coneTriangle (incl i)).mor₂ ≫ x = 0 := by
    obtain ⟨f, hf⟩ := rep (M := Pm i) (N := E.obj.shift 1) ((coneTriangle (incl i)).mor₂ ≫ x)
    exact hf.symm.trans (P_zero i ((cz_shift (zero_add 1)).2 e1) f)
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ ht x h1
  obtain ⟨ψ', rfl⟩ := (shiftFunctor (Ho (gam Q)) (1:ℤ)).map_surjective ψ
  have h2 : ψ' ≫ y = 0 := by
    obtain ⟨f, rfl⟩ := rep (M := Im i) (N := E.obj) ψ'
    obtain ⟨g, rfl⟩ := rep (M := E.obj) (N := N.obj.shift 1) y
    refine ((dgClosedToHomotopy ℂ).map_comp f g).symm.trans ?_
    exact I_comp i e2 ((cz_shift (zero_add 1)).2 n1) ((cz_shift (by norm_num)).2 n2) f g
  rw [hψ, Category.assoc, ← Functor.map_comp, h2, Functor.map_zero, comp_zero]

end Quiver

end RINGEL

end

section

namespace RINGEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES SMCD

theorem prod_map {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] {A F N : C} (x : A ⟶ F⟦(1:ℤ)⟧) (y : F ⟶ N⟦(1:ℤ)⟧) :
    (G.map x ≫ (G.commShiftIso (1:ℤ)).hom.app F) ≫ (G.map y ≫ (G.commShiftIso (1:ℤ)).hom.app N)⟦(1:ℤ)⟧' =
      G.map (x ≫ y⟦(1:ℤ)⟧') ≫ (G.commShiftIso (1:ℤ)).hom.app (N⟦(1:ℤ)⟧) ≫ ((G.commShiftIso (1:ℤ)).hom.app N)⟦(1:ℤ)⟧' := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Functor.commShiftIso_hom_naturality_assoc]

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the inclusion of `D` in the homotopy category -/
noncomputable abbrev inc : DQ Q ⥤ Ho (gam Q) := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι

/-- `H^p(E) = 0` if and only if there is no map `P_j → E[p]` for each node `j` -/
theorem cz_iff (E : Ho (gam Q)) (p : ℤ) : Cz E.obj p ↔ ∀ (j : Q) (f : Hof (Pm j) ⟶ E⟦p⟧), f = 0 := by
  constructor
  · intro h j f
    obtain ⟨g, hg⟩ := rep (M := Pm j) (N := E.obj.shift p) f
    exact hg.symm.trans (P_zero j ((cz_shift (zero_add p)).2 h) g)
  · intro h
    exact (cz_shift (zero_add p)).1 (cz_of_P fun j f => h j (Hm f))

/-- the cohomology of `E` lies in degree 0 -/
def Deg0 (E : DQ Q) : Prop := ∀ p : ℤ, p ≠ 0 → Cz E.obj.obj p

theorem deg0_iff (E : DQ Q) : Deg0 E ↔ ∀ p : ℤ, p ≠ 0 → ∀ (j : Q) (f : Hof (Pm j) ⟶ ((inc Q).obj E)⟦p⟧), f = 0 :=
  forall_congr' fun p => imp_congr_right fun _ => cz_iff E.obj p

theorem deg0_zero {E : DQ Q} (h : IsZero E) : Deg0 E :=
  (deg0_iff E).2 fun p _ j f => ((shiftFunctor (Ho (gam Q)) p).map_isZero ((inc Q).map_isZero h)).eq_of_tgt f 0

theorem deg0_iso {E F : DQ Q} (e : E ≅ F) (h : Deg0 F) : Deg0 E :=
  (deg0_iff E).2 fun p hp j f => by
    have h1 := (deg0_iff F).1 h p hp j (f ≫ ((shiftFunctor (Ho (gam Q)) p).mapIso ((inc Q).mapIso e)).hom)
    exact (cancel_mono _).1 (h1.trans zero_comp.symm)

/-- the class of the objects with cohomology in degree 0 is closed under extensions -/
theorem deg0_ext (A E D : DQ Q) (f : A ⟶ E) (g : E ⟶ D) (h : D ⟶ A⟦(1:ℤ)⟧) (t : Triangle.mk f g h ∈ distTriang (DQ Q)) (hA : Deg0 A) (hD : Deg0 D) : Deg0 E :=
  (deg0_iff E).2 fun p hp j u => by
    have t' := Triangle.shift_distinguished _ ((inc Q).map_distinguished _ t) p
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ t' u ((deg0_iff D).1 hD p hp j _)
    have h0 : w = 0 := (deg0_iff A).1 hA p hp j w
    rw [hw, h0]; exact zero_comp

theorem deg0_simple {i : Q} {S : DQ Q} (h : IsSimpleAt i S) : Deg0 S := by
  obtain ⟨x, hx, -, -, hl, -⟩ := h
  intro p hp z hz hd
  obtain ⟨c, y, hy⟩ := hl z hd
  refine ⟨DirectSum.decompose S.obj.obj.grading y (p - 1), ?_⟩
  rw [S.obj.obj.isCurvedDGRightModule.map_decompose, sub_add_cancel]
  have h1 : S.obj.obj.differential y = z - c • x := by rw [hy]; abel
  rw [h1, DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, DirectSum.decompose_of_mem_same _ hz,
    DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ c hx) (Ne.symm hp), sub_zero]

/-- an extension of simple objects has its cohomology in degree 0 -/
theorem deg0_hrt {S : Q → DQ Q} (hS : IsSimples S) {E : DQ Q} (h : Hrt S E) : Deg0 E := by
  induction h with
  | zero h => exact deg0_zero h
  | base h => obtain ⟨i, ⟨e⟩⟩ := h; exact deg0_iso e (deg0_simple (hS i))
  | step f g h t _ _ h1 h2 => exact deg0_ext _ _ _ f g h t h1 h2

theorem S_zero' (i : Q) {F N : DQ Q} (hF : Deg0 F) (hN : Deg0 N) (x : (inc Q).obj (So Q i) ⟶ ((inc Q).obj F)⟦(1:ℤ)⟧) (y : (inc Q).obj F ⟶ ((inc Q).obj N)⟦(1:ℤ)⟧) : x ≫ y⟦(1:ℤ)⟧' = 0 :=
  S_zero i (E := (inc Q).obj F) (N := (inc Q).obj N) (hF 1 one_ne_zero) (hF (-1) (by norm_num)) (hN 1 one_ne_zero) (hN (-1) (by norm_num)) x y

/-- a triangulated subcategory reads products of classes of degree 1 in the large category -/
theorem zero_of_map {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] [G.Faithful] [G.Additive] {A F N : C}
    (h : ∀ (x : G.obj A ⟶ (G.obj F)⟦(1:ℤ)⟧) (y : G.obj F ⟶ (G.obj N)⟦(1:ℤ)⟧), x ≫ y⟦(1:ℤ)⟧' = 0) (x : A ⟶ F⟦(1:ℤ)⟧) (y : F ⟶ N⟦(1:ℤ)⟧) : x ≫ y⟦(1:ℤ)⟧' = 0 := by
  refine G.map_injective ?_
  have h2 := (prod_map G x y).symm.trans (h _ _)
  rw [G.map_zero]
  exact (cancel_mono ((G.commShiftIso (1:ℤ)).hom.app (N⟦(1:ℤ)⟧) ≫ ((G.commShiftIso (1:ℤ)).hom.app N)⟦(1:ℤ)⟧')).1 (h2.trans zero_comp.symm)

/-- the product `S_i → F[1] → N[2]` is 0 in `D` -/
theorem So_zero (i : Q) : Zc (C := DQ Q) Deg0 (So Q i) := fun F N hF hN x y => zero_of_map (inc Q) (S_zero' i hF hN) x y

/-- **the product of two classes of degree 1 is 0**: `A` an extension of simple objects, `F` and `N` with cohomology in degree 0 -/
theorem hrt_zero (hl : ∀ i : Q, IsEmpty (i ⟶ i)) {S : Q → DQ Q} (hS : IsSimples S) {A : DQ Q} (h : Hrt S A) : Zc Deg0 A := by
  induction h with
  | zero h => exact Zc.zero h
  | base h =>
    obtain ⟨i, ⟨e⟩⟩ := h
    obtain ⟨e'⟩ := simple_unique (hl i) (hS i) (isSimpleAt_So i)
    exact (So_zero i).iso (e.trans e')
  | step f g h t hA _ h1 h2 => exact Zc.ext deg0_ext t (deg0_hrt hS hA) h1 h2

end Quiver

end RINGEL

end

section

namespace RINGEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

universe v u w

section Lin

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

theorem chh_iso {E E' F F' : C} (e : E ≅ E') (f : F ≅ F') : chh E F = chh E' F' := by
  unfold chh
  rw [LinearEquiv.finrank_eq (Linear.homCongr ℂ e f), LinearEquiv.finrank_eq (Linear.homCongr ℂ e ((shiftFunctor C (1:ℤ)).mapIso f))]

theorem chh_zero_left {E F : C} (h : IsZero E) : chh E F = 0 := by
  have h1 : Subsingleton (E ⟶ F) := ⟨fun a b => h.eq_of_src a b⟩
  have h2 : Subsingleton (E ⟶ F⟦(1:ℤ)⟧) := ⟨fun a b => h.eq_of_src a b⟩
  unfold chh
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]; rfl

theorem chh_zero_right {E F : C} (h : IsZero F) : chh E F = 0 := by
  have h1 : Subsingleton (E ⟶ F) := ⟨fun a b => h.eq_of_tgt a b⟩
  have h2 : Subsingleton (E ⟶ F⟦(1:ℤ)⟧) := ⟨fun a b => ((shiftFunctor C (1:ℤ)).map_isZero h).eq_of_tgt a b⟩
  unfold chh
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]; rfl

/-- `Hom(E, F[-1]) = 0` in the heart, if this holds for the objects `S i` -/
theorem neg_hrt {S : B → C} (h : ∀ i j, HZ (S i) ((S j)⟦(-1:ℤ)⟧)) {E F : C} (hE : Hrt S E) (hF : Hrt S F) : HZ E (F⟦(-1:ℤ)⟧) := by
  refine ExtCl.hzL (fun E' hE' => ?_) hE
  obtain ⟨i, ⟨e⟩⟩ := hE'
  refine HZ.isoL ?_ e
  refine (hz_shift (1:ℤ)).1 ((HZ.isoR ?_ ((shiftFunctorCompIsoId C (-1:ℤ) 1 (by norm_num)).app F)))
  refine ExtCl.hzR (fun F' hF' => ?_) hF
  obtain ⟨j, ⟨f⟩⟩ := hF'
  exact HZ.isoR (((hz_shift (1:ℤ)).2 (h i j)).isoR ((shiftFunctorCompIsoId C (-1:ℤ) 1 (by norm_num)).app (S j)).symm) f

variable [Fintype B]

/-- the form `∑ x_i y_i - ∑ q_ij x_i y_j` -/
def frm (q : B → B → ℤ) (x y : B → ℤ) : ℤ := ∑ i, x i * y i - ∑ i, ∑ j, q i j * x i * y j

theorem frm_add_left (q : B → B → ℤ) (x x' y : B → ℤ) : frm q (fun i => x i + x' i) y = frm q x y + frm q x' y := by
  unfold frm
  simp only [mul_add, add_mul, Finset.sum_add_distrib]; ring

theorem frm_add_right (q : B → B → ℤ) (x y y' : B → ℤ) : frm q x (fun i => y i + y' i) = frm q x y + frm q x y' := by
  unfold frm
  simp only [mul_add, Finset.sum_add_distrib]; ring

theorem frm_zero_left (q : B → B → ℤ) (y : B → ℤ) : frm q (fun _ => 0) y = 0 := by
  unfold frm; simp

theorem frm_zero_right (q : B → B → ℤ) (x : B → ℤ) : frm q x (fun _ => 0) = 0 := by
  unfold frm; simp

theorem frm_one [DecidableEq B] (q : B → B → ℤ) (a b : B) : frm q (fun i => if i = a then 1 else 0) (fun i => if i = b then 1 else 0) = (if a = b then 1 else 0) - q a b := by
  unfold frm
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- **the formula of Ringel in a heart**: `S` a family of objects, `v i` additive functions with `v i (S j) = δ_ij`, Hom spaces in the heart of finite dimension and `Hom(S i, S j[-1]) = 0`, the two surjectivity clauses for the heart. -/
theorem ringel [DecidableEq B] {S : B → C} {q : B → B → ℤ} {v : B → C → ℤ} (hv : ∀ i, Addv (v i)) (h1 : ∀ i j, v i (S j) = if i = j then 1 else 0) (hq : ∀ i j, chh (S i) (S j) = (if i = j then 1 else 0) - q i j)
    (h2 : ∀ E F : C, Module.Finite ℂ (E ⟶ F)) (h3 : ∀ i j, HZ (S i) ((S j)⟦(-1:ℤ)⟧)) (h4 : ∀ A, Hrt S A → Zc (Hrt S) A) {E F : C} (hE : Hrt S E) (hF : Hrt S F) :
    chh E F = frm q (fun i => v i E) (fun i => v i F) := by
  have hf {E F : C} (hE : Hrt S E) (hF : Hrt S F) : Hf E F := ⟨h2 _ _, h2 _ _, neg_hrt h3 hE hF⟩
  have hg (i : B) : Hrt S (S i) := .base ⟨i, ⟨Iso.refl _⟩⟩
  have key : ∀ i, ∀ F, Hrt S F → chh (S i) F = frm q (fun a => v a (S i)) (fun a => v a F) := by
    intro i F hF
    induction hF with
    | zero h =>
      rw [chh_zero_right h, show (fun a => v a _) = fun _ : B => (0:ℤ) from funext fun a => (hv a).zero h, frm_zero_right]
    | base h =>
      obtain ⟨j, ⟨e⟩⟩ := h
      rw [chh_iso (Iso.refl _) e, show (fun a => v a _) = fun a : B => v a (S j) from funext fun a => (hv a).iso e, hq]
      simp only [h1]
      rw [frm_one]
    | step f g h t hA hD i1 i2 =>
      rw [chh_right t (hf (hg i) hA) (hf (hg i) (ExtCl.step f g h t hA hD)) (hf (hg i) hD) (onto_right t (h4 _ (hg i)) hA hD), i1, i2]
      exact (frm_add_right q _ _ _).symm.trans (congrArg (frm q _) (funext fun a => (hv a _ t).symm))
  induction hE with
  | zero h =>
    rw [chh_zero_left h, show (fun a => v a _) = fun _ : B => (0:ℤ) from funext fun a => (hv a).zero h, frm_zero_left]
  | base h =>
    obtain ⟨j, ⟨e⟩⟩ := h
    rw [chh_iso e (Iso.refl _), key j F hF, show (fun a => v a _) = fun a : B => v a (S j) from funext fun a => (hv a).iso e]
  | step f g h t hA hD i1 i2 =>
    rw [chh_left t (hf hA hF) (hf (ExtCl.step f g h t hA hD) hF) (hf hD hF) (onto_left t (h4 _ hD) hA hF), i1, i2]
    exact (frm_add_left q _ _ _).symm.trans (congrArg (fun x => frm q x fun i => v i F) (funext fun a => (hv a _ t).symm))

/-- the value of an additive function on an object with a given class vector -/
theorem vec_eq {ξ : C → ℤ} (hξ : Addv ξ) {S : B → C} {E : C} {e : B → ℤ} (h : cls E = ∑ i, e i • cls (S i)) : ξ E = ∑ i, e i * ξ (S i) := by
  let φ : K0 C →+ ℤ := QuotientAddGroup.lift (Rel C) (FreeAbelianGroup.lift ξ) ((AddSubgroup.closure_le _).2 (by
    rintro _ ⟨t, ht, rfl⟩
    show FreeAbelianGroup.lift ξ _ = 0
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hξ t ht]; abel))
  have hφ (X : C) : φ (cls X) = ξ X := FreeAbelianGroup.lift_apply_of ξ X
  rw [← hφ, h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hφ, smul_eq_mul]

end Lin

end RINGEL

end

section

namespace RINGEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG SMCD

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **K3 (d)**, for each finite quiver without loops: no named hypothesis -/
theorem k3d_of (hl : ∀ i : B, IsEmpty (i ⟶ i)) : SKEL.K3d B := by
  intro S hS F' F F'' N a b c t h1 _ h3 hN
  exact ⟨onto_left t (hrt_zero hl hS h3) (deg0_hrt hS h1) (deg0_hrt hS hN), onto_right t (hrt_zero hl hS hN) (deg0_hrt hS h1) (deg0_hrt hS h3)⟩

/-- **K3 (c)**, for each finite quiver without loops, from K3 (b) -/
theorem k3c_of (hl : ∀ i : B, IsEmpty (i ⟶ i)) (hb : SKEL.K3b B) : SKEL.K3c B := by
  intro S hS E F hE hF e f he hf
  obtain ⟨b1, -, b3⟩ := hb
  have hv (i : B) : Addv (K0FREE.chiD (Q := B) i) := K0FREE.chiD_add i
  have h1 (i j : B) : K0FREE.chiD i (S j) = if i = j then 1 else 0 := K0FREE.chiD_simple (hS j)
  have hx {E : DQ B} {e : B → ℤ} (he : SKEL.IsVec S E e) : (fun i => K0FREE.chiD i E) = e := funext fun i => by
    rw [vec_eq (hv i) he]; simp [h1]
  have key := ringel (S := S) (q := fun i j => (Fintype.card (j ⟶ i) : ℤ)) hv h1 (fun i j => ?_) b1 (fun i j g => ?_) (fun A hA F N hF hN => hrt_zero hl hS hA F N (deg0_hrt hS hF) (deg0_hrt hS hN)) hE hF
  · rw [hx he, hx hf] at key
    exact key
  · have h0 := b3 S hS i j 0
    have h2 := b3 S hS i j 1
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl] at h2
    have h4 : Module.finrank ℂ (S i ⟶ S j) = if i = j then 1 else 0 := (LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl (S i)) (sh0 (S j)))).symm.trans h0
    unfold chh
    rw [h2, h4]
    push_cast; rfl
  · have h0 := b3 S hS i j (-1)
    norm_num at h0
    have := b1 (S i) ((S j)⟦(-1:ℤ)⟧)
    exact (Module.finrank_zero_iff.1 h0).elim g 0

end RINGEL

end
