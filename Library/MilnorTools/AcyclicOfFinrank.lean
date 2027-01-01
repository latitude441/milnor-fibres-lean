/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Grading
import all Library.ThirdParty.Algebra.Homology.Ginzburg.ThreeDimensional
public import Library.MilnorTools.OrientBelongs
public import Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.TrivialCoeff

@[expose] public section

/-!
# The simple objects of the finite-dimensional derived category of a Ginzburg algebra: existence, uniqueness, generation

HAND PROOF. Let `Γ` be the Ginzburg algebra of a finite quiver without potential. The category consists of the K-projective dg modules with finite cohomology, up to homotopy; `ε_i` is the character that reads the coefficient of the trivial path `e_i`. (1) General facts: a K-projective acyclic module is 0 (`isZero_of`); the cone of a quasi-isomorphism is acyclic (`acyclic_cone`); maps from a K-projective module lift through a quasi-isomorphism (`lift`). (2) Existence. `P_i = e_i Γ` is K-projective: for a closed map `f` to an acyclic module write `f(e_i) = dm`; then `x ↦ m x` is a homotopy to 0. `I_i = e_i Γ_+` is K-projective (`kproj_I`): `Γ_+` is free on the arrows, so a homotopy is determined by its values on the arrows. Choose them first for the arrows with differential 0. The differential of each loop is in the right ideal of those arrows (`d_arrow_mem`), so the value on a loop can be chosen in a second step, because the element that must be a boundary is then a cocycle. Let `S_i` be the cone of `I_i → P_i`. It is K-projective, and its cohomology is the line of `e_i`: a cocycle `(w, u)` differs from `ε_i(u) e_i` by the boundary of `(u - ε_i(u) e_i, 0)`, and `ε_i` is 0 on the boundaries (`Sm_line`, `eps_bnd`). (3) `map_simple`: let `E` be K-projective without cohomology in positive degrees, let `z₀` be a cocycle of degree 0 so that `z₀ e_i` is not a boundary, and let `z e_k` be a boundary for each such cocycle `z` and each arrow `i → k`. Choose a linear function `φ` that is 0 on the boundaries and not 0 at `z₀ e_i`. On the truncation of `E` to the degrees `≤ 0` the map `x ↦ φ(x_0 e_i)` is a closed map to the one-dimensional module of `ε_i`; it is linear over `Γ` by the condition on the arrows. The truncation is quasi-isomorphic to `E` and `S_i` to the one-dimensional module, so by (1) the map lifts to a map `E → S_i` that is not 0 on the class of `z₀`. (4) Uniqueness (`simple_unique`): if there is no loop at `i`, a simple object `M` at `i` satisfies the conditions of (3). The map `M → S_i` is an isomorphism of the cohomology lines, so its cone is acyclic and it is an isomorphism. (5) Generation (`k0gen`): let the quiver have no oriented circle and let `f` be an additive function that is 0 on the `S_i`. Use induction on the dimension of the cohomology of `M`. If it is 0, then `M = 0`. Else shift `M` so that its top degree is 0; a shift only changes the sign of `f`. Among the nodes `i` for which some `z e_i` is not a boundary, take one without arrows to the others (`exists_sink`). Then (3) gives a map `g : M → S_i` that is not 0 on cohomology, and the cone of `g` has a smaller cohomology (`cone_lt`). So `f(cone g) = 0`, and `f(M) = f(S_i) - f(cone g) = 0`. (6) An orientation of a finite Dynkin diagram has no oriented circle, because the diagram is a forest (`no_circle`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace SIMPLES

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG

section Add

universe w v u

/-- `f` is an additive function on the objects of a triangulated category: `f(E_2) = f(E_1) + f(E_3)` for each distinguished triangle `E_1 → E_2 → E_3 → E_1[1]`. This is a homomorphism `K_0(C) → ℂ`. (The text of `STABZ.IsAdd`.) -/
def IsAdd {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (f : C → ℂ) : Prop :=
  ∀ t ∈ distTriang C, f t.obj₂ = f t.obj₁ + f t.obj₃

/-- The same with values in any abelian group `G`: a homomorphism `K_0(C) → G`. -/
def IsAddG {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type w} [AddCommGroup G] (f : C → G) : Prop :=
  ∀ t ∈ distTriang C, f t.obj₂ = f t.obj₁ + f t.obj₃

end Add

section Statement

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- `S i` is the simple object at the node `i` of the standard heart, for each `i`. (The text of `STABZ.IsSimples`.) -/
def IsSimples (S : B → DQ B) : Prop := ∀ i, IsSimpleAt i (S i)

/-- The classes `[S_i]` generate `K_0(D)`, tested on the additive functions: an additive function of the objects that is 0 at each `S_i` is 0. (The text of `STABZ.K0Gen`.) -/
def K0Gen (S : B → DQ B) : Prop :=
  ∀ f : DQ B → ℂ, IsAdd f → (∀ i, f (S i) = 0) → ∀ E, f E = 0

/-- The classes `[S_i]` generate the group `K_0(D)`: an additive function of the objects with values in an abelian group that is 0 at each `S_i` is 0. -/
def K0GenG (S : B → DQ B) : Prop :=
  ∀ (G : Type 1) [AddCommGroup G] (f : DQ B → G), IsAddG f → (∀ i, f (S i) = 0) → ∀ E, f E = 0

end Statement

def UNIT_SIMPLES : Prop :=
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (i : B), ∃ S : DQ B, IsSimpleAt i S) ∧
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (i : B), IsEmpty (i ⟶ i) → ∀ S S' : DQ B, IsSimpleAt i S → IsSimpleAt i S' → Nonempty (S ≅ S')) ∧
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ (i : B) (p : Quiver.Path i i), p.length = 0) → ∀ S : B → DQ B, IsSimples S → K0Gen S ∧ K0GenG S) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    (∃ S : B → DQ B, IsSimples S) ∧ (∀ S S' : B → DQ B, IsSimples S → IsSimples S' → ∀ i, Nonempty (S i ≅ S' i)) ∧ ∀ S : B → DQ B, IsSimples S → K0Gen S ∧ K0GenG S)

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

/-- the cochains of degree -1 -/
abbrev Cm (M N : Mdl h) := dgRightModuleCochains (R := ℂ) (A := A) (ℳ := M.grading) (ℳN := N.grading) (-1)

abbrev Hof (M : Mdl h) : Ho h := DGHomotopyCategory.of ℂ M

/-- the class of a closed map in the homotopy category -/
noncomputable abbrev Hm {M N : Mdl h} (f : Cl M N) : Hof M ⟶ Hof N := (dgClosedToHomotopy ℂ).map f

theorem hm_zero_iff {M N : Mdl h} (f : Cl M N) : Hm f = 0 ↔ ∃ k : Cm M N, ∀ x : M, closedHom f x = N.differential (k.1 x) + k.1 (M.differential x) := by
  have h0 : Hm (0 : Cl M N) = 0 := (dgClosedToHomotopy ℂ).map_zero _ _
  rw [← h0, quotient_map_eq_iff_exists_homotopy]
  simp only [closedHom_zero, LinearMap.zero_apply, sub_zero]

/-- two closed maps with the same class agree on the cocycles up to boundaries -/
theorem hm_eq {M N : Mdl h} {f g : Cl M N} (e : Hm f = Hm g) {z : M} (hz : M.differential z = 0) : ∃ y : N, closedHom f z = closedHom g z + N.differential y := by
  obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 e
  refine ⟨k.1 z, ?_⟩
  have := hk z
  rw [hz, map_zero, add_zero] at this
  rw [← this]; abel

theorem kproj_iff (M : Mdl h) : KProj h (Hof M) ↔ ∀ N : Mdl h, Acyclic h (Hof N) → ∀ f : Cl M N, ∃ k : Cm M N, ∀ x : M, closedHom f x = N.differential (k.1 x) + k.1 (M.differential x) := by
  constructor
  · intro hM N hN f
    exact (hm_zero_iff f).1 (hM (Hm f) hN)
  · intro hM N f hN
    obtain ⟨g, rfl⟩ := rep (M := M) (N := N.obj) f
    exact (hm_zero_iff g).2 (hM N.obj hN g)

theorem isZero_of {M : Mdl h} (hK : KProj h (Hof M)) (hA : Acyclic h (Hof M)) : IsZero (Hof M) :=
  (IsZero.iff_id_eq_zero _).2 (hK _ hA)

theorem kproj_cone {M N : Mdl h} (f : Cl M N) (hM : KProj h (Hof M)) (hN : KProj h (Hof N)) : KProj h (Hof (cone f)) :=
  (KProj h).ext_of_isTriangulatedClosed₃ _ (coneTriangle_distinguished f) hM hN

/-- the cone of a quasi-isomorphism is acyclic -/
theorem acyclic_cone {M N : Mdl h} (f : Cl M N) (hs : ∀ y : N, N.differential y = 0 → ∃ x : M, M.differential x = 0 ∧ ∃ w : N, y = closedHom f x + N.differential w)
    (hi : ∀ x : M, M.differential x = 0 → ∀ w : N, closedHom f x = N.differential w → ∃ u : M, M.differential u = x) : Acyclic h (Hof (cone f)) := by
  rintro ⟨x, y⟩ hxy
  have h0 := (cone_differential_apply f (x, y)).symm.trans hxy
  have hx : M.differential x = 0 := by simpa using congrArg Prod.fst h0
  have hy : closedHom f x + N.differential y = 0 := congrArg Prod.snd h0
  obtain ⟨u, hu⟩ := hi x hx (-y) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hy)
  obtain ⟨x', hx', w, hw⟩ := hs (closedHom f u + y) (by rw [map_add, differential_closedHom, hu, hy])
  refine ⟨((x' - u, w) : M × N), (cone_differential_apply f (x' - u, w)).trans (Prod.ext ?_ ?_)⟩
  · show -M.differential (x' - u) = x
    rw [map_sub, hx', hu]; abel
  · show closedHom f (x' - u) + N.differential w = y
    have : N.differential w = closedHom f u + y - closedHom f x' := by rw [hw]; abel
    rw [this, map_sub]; abel

theorem lift {M N E : Mdl h} (f : Cl M N) (hf : Acyclic h (Hof (cone f))) (hE : KProj h (Hof E)) (g : Cl E N) : ∃ g' : Cl E M, Hm (g' ≫ f) = Hm g := by
  have h0 : Hm g ≫ (coneTriangle f).mor₂ = 0 := hE _ hf
  obtain ⟨u, hu⟩ := (coneTriangle f).coyoneda_exact₂ (coneTriangle_distinguished f) (Hm g) h0
  obtain ⟨g', rfl⟩ := rep (M := E) (N := M) u
  exact ⟨g', ((dgClosedToHomotopy ℂ).map_comp _ _).trans hu.symm⟩

/-- a boundary of degree `p` is the differential of an element of degree `p - 1` -/
theorem hom_bnd (M : Mdl h) {p q : ℤ} (hpq : q + 1 = p) {x y : M} (hx : x ∈ M.grading p) (hy : M.differential y = x) : ∃ y' ∈ M.grading q, M.differential y' = x := by
  refine ⟨_, (DirectSum.decompose M.grading y q).2, ?_⟩
  rw [M.isCurvedDGRightModule.map_decompose, hy, hpq, DirectSum.decompose_of_mem_same _ hx]

end Gen

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

/-- the dg submodule on a homogeneous right submodule that the differential keeps -/
@[implicit_reducible]
noncomputable def sub (M : Mdl h) (U : Submodule Aᵐᵒᵖ M) (hU : ∀ p, ∀ x ∈ U, (DirectSum.decompose M.grading x p : M) ∈ U) (hd : ∀ x ∈ U, M.differential x ∈ U) : Mdl h := by
  letI : DirectSum.Decomposition (fun p => (M.grading p).comap (U.subtype.restrictScalars ℂ)) :=
    (DirectSum.isInternal_comap M.grading _ (U.subtype.restrictScalars ℂ) Subtype.val_injective (fun _ _ => Iff.rfl) fun p x => ⟨⟨_, hU p x.1 x.2⟩, rfl⟩).chooseDecomposition
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece (fun p => (M.grading p).comap (U.subtype.restrictScalars ℂ)) :=
    ⟨fun {i j a x} ha hx => SetLike.GradedSMul.smul_mem (B := M.grading) ha hx⟩
  exact
    { carrier := U
      grading := fun p => (M.grading p).comap (U.subtype.restrictScalars ℂ)
      differential := LinearMap.codRestrict (U.restrictScalars ℂ) (M.differential.comp (U.subtype.restrictScalars ℂ)) fun x => hd x.1 x.2
      isCurvedDGRightModule :=
        { isHomogeneous := LinearMap.isHomogeneous_def.2 fun p x hx => M.isCurvedDGRightModule.isHomogeneous.map_mem (x := x.1) hx
          leibniz := fun {q x} hx a => Subtype.ext (M.isCurvedDGRightModule.leibniz (x := x.1) hx a)
          sq_eq := fun x => Subtype.ext (M.isCurvedDGRightModule.sq_eq x.1) } }

section Sub

variable (M : Mdl h) (U : Submodule Aᵐᵒᵖ M) (hU : ∀ p, ∀ x ∈ U, (DirectSum.decompose M.grading x p : M) ∈ U) (hd : ∀ x ∈ U, M.differential x ∈ U)

/-- the inclusion of a dg submodule -/
noncomputable def subι : Cl (sub M U hU hd) M := closedHomOf (M := sub M U hU hd) (N := M) U.subtype (fun p x hx => hx) fun x => rfl

theorem subι_apply (x : sub M U hU hd) : closedHom (subι M U hU hd) x = x.1 := by
  exact LinearMap.congr_fun (closedHom_closedHomOf (M := sub M U hU hd) (N := M) U.subtype (fun p x hx => hx) fun x => rfl) x

end Sub

variable (h) in
noncomputable abbrev reg : Mdl h := CurvedDGRightModuleCat.of h.isDGRightModule.isCurvedDGRightModule_zero

/-- right multiplication of an element of degree `q` with an element of degree `p` -/
theorem act_mem (M : Mdl h) {p q r : ℤ} (hr : p + q = r) {a : A} (ha : a ∈ 𝒜 p) {x : M} (hx : x ∈ M.grading q) : op a • x ∈ M.grading r := by
  have := SetLike.GradedSMul.smul_mem (B := M.grading) (((InternalGrading.ofDecomposition 𝒜).op_mem_opposite_piece_iff p a).2 (by simpa using ha)) hx
  rwa [vadd_eq_add, hr] at this

/-- **the cone of a map onto a line of cohomology**: if the cohomology of `S` is the line of `g(z₀)`, the cohomology of the cone of `g : E → S` is smaller than that of `E` -/
theorem cone_lt {E S : Mdl h} (g : Cl E S) {z₀ : E} (h0 : E.differential z₀ = 0) (hg : ∀ y, S.differential y ≠ closedHom g z₀)
    (hS : ∀ s, S.differential s = 0 → ∃ (c : ℂ) (y : S), s = c • closedHom g z₀ + S.differential y) [Module.Finite ℂ (Coh E)] :
    Module.Finite ℂ (Coh (h := h) (cone g)) ∧ Module.finrank ℂ (Coh (h := h) (cone g)) < Module.finrank ℂ (Coh E) := by
  have hD (x : E × S) : (cone g).differential x = (-E.differential x.1, closedHom g x.1 + S.differential x.2) := cone_differential_apply g x
  have hk (x : LinearMap.ker (cone g).differential) : E.differential (x.1 : E × S).1 = 0 ∧ closedHom g (x.1 : E × S).1 + S.differential (x.1 : E × S).2 = 0 := by
    have h1 := (hD x.1).symm.trans x.2
    exact ⟨by simpa using congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  let φ : LinearMap.ker (cone g).differential →ₗ[ℂ] LinearMap.ker E.differential :=
    { toFun := fun x => ⟨(x.1 : E × S).1, (hk x).1⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hφ : bnd (h := h) (cone g) ≤ (bnd E).comap φ := by
    rintro x ⟨y, hy⟩
    have h1 : -E.differential (y : E × S).1 = (x.1 : E × S).1 := congrArg Prod.fst ((hD y).symm.trans hy)
    exact ⟨-(y : E × S).1, by rw [map_neg]; exact h1⟩
  let Φ : Coh (h := h) (cone g) →ₗ[ℂ] Coh E := (bnd (h := h) (cone g)).mapQ (bnd E) φ hφ
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun q hq => ?_
    obtain ⟨x, rfl⟩ := (bnd (h := h) (cone g)).mkQ_surjective q
    have h1 : (bnd E).mkQ (φ x) = 0 := hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨m, hm⟩ := h1
    have hm' : E.differential m = (x.1 : E × S).1 := hm
    obtain ⟨c, y, hy⟩ := hS ((x.1 : E × S).2 + closedHom g m) (by
      rw [map_add, differential_closedHom, hm', add_comm]; exact (hk x).2)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨((c • z₀ - m, y) : E × S), (hD _).trans (Prod.ext ?_ ?_)⟩
    · show -E.differential (c • z₀ - m) = (x.1 : E × S).1
      rw [map_sub, map_smul, h0, smul_zero, hm']; abel
    · show closedHom g (c • z₀ - m) + S.differential y = (x.1 : E × S).2
      have : S.differential y = (x.1 : E × S).2 + closedHom g m - c • closedHom g z₀ := by rw [hy]; abel
      rw [this, map_sub, show closedHom g (c • z₀) = c • closedHom g z₀ from ((closedHom g).restrictScalars ℂ).map_smul c z₀]; abel
  have hfin : Module.Finite ℂ (Coh (h := h) (cone g)) := Module.Finite.of_injective Φ hinj
  refine ⟨hfin, ?_⟩
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine Submodule.finrank_lt fun htop => ?_
  obtain ⟨q, hq⟩ : (bnd E).mkQ ⟨z₀, h0⟩ ∈ LinearMap.range Φ := htop ▸ Submodule.mem_top
  obtain ⟨x, rfl⟩ := (bnd (h := h) (cone g)).mkQ_surjective q
  have h1 : (bnd E).mkQ (φ x - ⟨z₀, h0⟩) = 0 := by rw [map_sub, sub_eq_zero]; exact hq
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨m, hm⟩ := h1
  have hm' : E.differential m = (x.1 : E × S).1 - z₀ := hm
  refine hg (-(x.1 : E × S).2 - closedHom g m) ?_
  have h2 := (hk x).2
  rw [map_sub, map_neg, differential_closedHom, hm', map_sub, ← eq_neg_of_add_eq_zero_left h2]; abel

theorem acyclic_of_finrank {M : Mdl h} [Module.Finite ℂ (Coh M)] (h0 : Module.finrank ℂ (Coh M) = 0) : Acyclic h (Hof M) := by
  intro x hx
  have := Module.finrank_zero_iff.1 h0
  have h1 : (bnd M).mkQ ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact h1

theorem finrank_pos {M : Mdl h} [Module.Finite ℂ (Coh M)] (h0 : Module.finrank ℂ (Coh M) ≠ 0) : ∃ x : M, M.differential x = 0 ∧ ∀ y, M.differential y ≠ x := by
  by_contra hc
  push Not at hc
  refine h0 (Module.finrank_zero_iff.2 ⟨fun a b => ?_⟩)
  have key : ∀ q : Coh M, q = 0 := fun q => by
    obtain ⟨x, rfl⟩ := (bnd M).mkQ_surjective q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hc x.1 x.2
  rw [key a, key b]

end Gen

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the algebra `Γ` -/
abbrev Gm : Type := pathAlgebra ℂ (GinzburgQuiver Q)

variable (Q) in
/-- the pieces of `Γ` -/
noncomputable abbrev Gr : ℤ → Submodule ℂ (Gm Q) := gradeBy ℂ (ginzburgThreeDegree (Q := Q))

variable (Q) in
/-- the differential of `Γ` -/
noncomputable abbrev dG : Gm Q →ₗ[ℂ] Gm Q := ginzburgThreeDifferential (Q := Q) ℂ 0

/-- the idempotent `e_i` -/
noncomputable abbrev ei (i : Q) : Gm Q := vertexIdempotent ℂ (show GinzburgQuiver Q from i)

/-- the character `ε_i` of `Γ`: the coefficient of the trivial path at `i` -/
noncomputable def eps (i : Q) : Gm Q →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : GinzburgQuiver Q => ℂ) i).comp (trivialCoeff ℂ (GinzburgQuiver Q))

theorem eps_apply (i : Q) (x : Gm Q) : eps i x = trivialCoeff ℂ (GinzburgQuiver Q) x i := rfl

theorem eps_self (i : Q) : eps i (ei i) = 1 := by
  classical
  rw [eps_apply, trivialCoeff_vertexIdempotent]; exact Pi.single_eq_same (M := fun _ : GinzburgQuiver Q => ℂ) _ _

theorem eps_ne {i j : Q} (hij : i ≠ j) : eps i (ei j) = 0 := by
  classical
  rw [eps_apply, trivialCoeff_vertexIdempotent]; exact Pi.single_eq_of_ne (M := fun _ : GinzburgQuiver Q => ℂ) hij _

theorem eps_arrow (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : eps i (ofArrow e) = 0 := by
  rw [eps_apply, trivialCoeff_ofArrow]; rfl

theorem ei_mem (i : Q) : ei i ∈ Gr Q 0 := vertexIdempotent_mem_gradeBy_zero _ _

theorem ei_mul (i : Q) : ei i * ei i = ei i := vertexIdempotent_mul_self _

theorem d_ei (i : Q) : dG Q (ei i) = 0 := ginzburgThreeDifferential_vertexIdempotent ℂ 0 _

theorem d_ei_mul (i : Q) (x : Gm Q) : dG Q (ei i * x) = ei i * dG Q x := by
  rw [(gam Q).leibniz (ei_mem i) x, d_ei, zero_mul, zero_add, Int.negOnePow_zero, one_smul]

/-- the character is 0 in the degrees that are not 0 -/
theorem eps_deg (i : Q) {p : ℤ} (hp : p ≠ 0) {x : Gm Q} (hx : x ∈ Gr Q p) : eps i x = 0 := by
  rw [eps_apply, trivialCoeff_apply]
  by_contra h
  exact hp (((mem_gradeBy_iff.1 hx) _ (Finsupp.mem_support_iff.2 h)).symm.trans (by simp))

theorem deg_le : ∀ {a b : GinzburgQuiver Q} (e : a ⟶ b), ginzburgThreeDegree (Q := Q) e ≤ 0
  | _, _, .double (.inl a) => (ginzburgThreeDegree_double_inl a).le
  | _, _, .double (.inr a) => (ginzburgThreeDegree_double_inr a).le.trans (by norm_num)
  | _, _, .loop v => (ginzburgThreeDegree_loop v).le.trans (by norm_num)

/-- `Γ` lies in the degrees `≤ 0` -/
theorem gr_pos {p : ℤ} (hp : 0 < p) {x : Gm Q} (hx : x ∈ Gr Q p) : x = 0 := by
  have hw : ∀ {a b : GinzburgQuiver Q} (q : Quiver.Path a b), q.addWeight (ginzburgThreeDegree (Q := Q)) ≤ 0 := by
    intro a b q
    induction q with
    | nil => simp
    | cons q e ih =>
      have := deg_le e
      rw [Quiver.Path.addWeight_cons]; omega
  have h0 : (pathAlgebraBasis ℂ (GinzburgQuiver Q)).repr x = 0 := by
    ext y
    by_contra h
    have := (mem_gradeBy_iff.1 hx) y (Finsupp.mem_support_iff.2 h)
    have := hw y.2.2
    omega
  exact (LinearEquiv.map_eq_zero_iff _).1 h0

/-- the arrows with the differential 0 -/
def Z0 : Set (Gm Q) := {x | ∃ (j k : GinzburgQuiver Q) (e : j ⟶ k), x = ofArrow e ∧ dG Q (ofArrow e) = 0}

variable (Q) in
/-- the arrows -/
def Ar : Set (Gm Q) := {x | ∃ (j k : GinzburgQuiver Q) (e : j ⟶ k), x = ofArrow e}

theorem d_double {i j : Q} : ∀ a : (i ⟶ j) ⊕ (j ⟶ i), dG Q (ofArrow (GinzburgHom.double a)) = 0
  | .inl a => ginzburgThreeDifferential_ofArrow_original ℂ 0 a
  | .inr a => (ginzburgThreeDifferential_ofArrow_reverse ℂ 0 a).trans (by simp)

theorem d_loop (v : Q) : dG Q (ofArrow (GinzburgHom.loop v)) = ginzburgMap ℂ (localPreprojectiveRelator ℂ v) := ginzburgThreeDifferential_ofArrow_loop ℂ 0 v

theorem loop_mem (v : Q) : (ofArrow (GinzburgHom.loop v) : Gm Q) ∈ Gr Q (-2) := by
  have := ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) (GinzburgHom.loop v)
  rwa [ginzburgThreeDegree_loop v] at this

theorem d_arrow_deg (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), eps i (dG Q (ofArrow e)) = 0
  | _, _, .double a => (congrArg _ (d_double a)).trans (map_zero _)
  | _, _, .loop v => eps_deg i (p := -2 + 1) (by norm_num) ((gam Q).map_mem (loop_mem v))

theorem double_mul_mem {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) (y : Gm Q) : ofArrow (GinzburgHom.double a) * y ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)) :=
  Submodule.smul_mem _ (op y) (Submodule.subset_span ⟨i, j, _, rfl, d_double a⟩)

/-- the differential of an arrow is in the right ideal of the arrows with the differential 0 -/
theorem d_arrow_mem : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), dG Q (ofArrow e) ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))
  | _, _, .double a => by
    have := d_double a
    exact (show dG Q (ofArrow (GinzburgHom.double a)) = 0 from this) ▸ Submodule.zero_mem _
  | _, _, .loop v => by
    refine (d_loop v).symm ▸ ?_
    rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · rw [map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow]
      exact double_mul_mem _ _
    · rw [map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow]
      exact double_mul_mem _ _

/-- `ε_i d = 0` -/
theorem eps_d (i : Q) (x : Gm Q) : eps i (dG Q x) = 0 := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul]
    obtain ⟨a, b, p⟩ := y
    suffices eps i (dG Q (ofPath ⟨a, b, p⟩)) = 0 by rw [this, smul_zero]
    induction p with
    | nil => rw [← vertexIdempotent_eq_ofPath]; exact (congrArg _ (d_ei (Q := Q) a)).trans (map_zero _)
    | cons p e ih =>
      rw [← ofArrow_mul_ofPath, (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e), map_add, map_mul, d_arrow_deg (Q := Q), zero_mul, zero_add, Units.smul_def, map_zsmul, map_mul, eps_arrow (Q := Q), zero_mul, smul_zero]

theorem sum_eps_ei (a : Q) : ∑ j : Q, eps j (ei a) • ei j = ei a := by
  classical
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [eps_ne hj, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), eps_self, one_smul]

/-- each element of `Γ` is a combination of the trivial paths and an element of the right ideal of the arrows -/
theorem gen (x : Gm Q) : x - ∑ j : Q, eps j x • ei j ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    simp only [map_add, add_smul, Finset.sum_add_distrib]; abel
  | single y c =>
    have key : (ofPath y : Gm Q) - ∑ j : Q, eps j (ofPath y : Gm Q) • ei j ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
      obtain ⟨a, b, p⟩ := y
      cases p with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath]
        have := sum_eps_ei (Q := Q) a
        exact (sub_eq_zero.2 this.symm : (vertexIdempotent ℂ a : Gm Q) - _ = 0) ▸ Submodule.zero_mem _
      | cons p e =>
        rw [← ofArrow_mul_ofPath, Finset.sum_eq_zero fun j _ => by rw [map_mul, eps_arrow, zero_mul, zero_smul], sub_zero]
        exact Submodule.smul_mem _ (op (ofPath _)) (Submodule.subset_span ⟨_, _, e, rfl⟩)
    have := ((Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)).restrictScalars ℂ).smul_mem c key
    rw [single_eq_smul_ofPath]
    convert (Submodule.restrictScalars_mem _ _ _).1 this using 1
    simp only [map_smul, smul_sub, Finset.smul_sum, smul_assoc]

end Quiver

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- `P_i = e_i Γ` -/
def PU (i : Q) : Submodule (Gm Q)ᵐᵒᵖ (Gm Q) where
  carrier := {x | ei i * x = x}
  add_mem' {x y} hx hy := show ei i * (x + y) = x + y by rw [mul_add, show ei i * x = x from hx, show ei i * y = y from hy]
  zero_mem' := mul_zero _
  smul_mem' c x hx := by
    show ei i * (x * c.unop) = x * c.unop
    rw [← mul_assoc, show ei i * x = x from hx]

/-- `I_i = e_i Γ_+` -/
def IU (i : Q) : Submodule (Gm Q)ᵐᵒᵖ (Gm Q) where
  carrier := {x | ei i * x = x ∧ eps i x = 0}
  add_mem' {x y} hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨mul_zero _, map_zero _⟩
  smul_mem' c x hx := by
    refine ⟨?_, ?_⟩
    · show ei i * (x * c.unop) = x * c.unop
      rw [← mul_assoc, hx.1]
    · show eps i (x * c.unop) = 0
      rw [map_mul, hx.2, zero_mul]

theorem ei_dec (i : Q) (p : ℤ) (x : Gm Q) : (DirectSum.decompose (Gr Q) (ei i * x) p : Gm Q) = ei i * DirectSum.decompose (Gr Q) x p := by
  have := DirectSum.coe_decompose_mul_add_of_left_mem (Gr Q) (j := p) (b := x) (ei_mem i)
  rwa [zero_add] at this

theorem eps_dec (i : Q) (p : ℤ) {x : Gm Q} (hx : eps i x = 0) : eps i (DirectSum.decompose (Gr Q) x p : Gm Q) = 0 := by
  classical
  by_cases hp : p = 0
  · subst hp
    rw [← DirectSum.sum_support_decompose (Gr Q) x, map_sum] at hx
    by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose (Gr Q) x).support
    · rwa [Finset.sum_eq_single_of_mem 0 h0 fun q _ hq => eps_deg i hq (SetLike.coe_mem _)] at hx
    · rw [DFinsupp.notMem_support_iff.1 h0]; exact map_zero _
  · exact eps_deg i hp (SetLike.coe_mem _)

noncomputable abbrev Pm (i : Q) : Mdl (gam Q) := sub (reg (gam Q)) (PU i) (fun p x hx => (ei_dec i p x).symm.trans (by rw [show ei i * x = x from hx]))
  fun x hx => (d_ei_mul i x).symm.trans (congrArg _ hx)

noncomputable abbrev Im (i : Q) : Mdl (gam Q) := sub (reg (gam Q)) (IU i) (fun p x hx => ⟨(ei_dec i p x).symm.trans (by rw [show ei i * x = x from hx.1]), eps_dec i p hx.2⟩)
  fun x hx => ⟨(d_ei_mul i x).symm.trans (congrArg _ hx.1), eps_d i x⟩

/-- `P_i` is K-projective -/
theorem kproj_P (i : Q) : KProj (gam Q) (Hof (Pm i)) := by
  refine (kproj_iff _).2 fun N hN f => ?_
  let e : Pm i := ⟨ei i, ei_mul i⟩
  have he : (Pm i).differential e = 0 := Subtype.ext (d_ei i)
  obtain ⟨y, hy⟩ := hN (closedHom f e) ((differential_closedHom f e).trans (by rw [he, map_zero]))
  obtain ⟨m, hm, hm'⟩ := hom_bnd N (p := 0) (q := -1) (by norm_num) (closedHom_mem f (show e ∈ (Pm i).grading 0 from ei_mem i)) hy
  let K : Pm i →ₗ[(Gm Q)ᵐᵒᵖ] N :=
    { toFun := fun x => op x.1 • m
      map_add' := fun x y => by
        show op (x.1 + y.1) • m = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • m = c • op x.1 • m
        rw [op_mul, op_unop, mul_smul] }
  refine ⟨⟨K, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => act_mem N rfl (show x.1 ∈ Gr Q p from hx) hm)⟩, fun x => ?_⟩
  have h1 : x = op x.1 • e := Subtype.ext (show x.1 = ei i * x.1 from x.2.symm)
  have h2 : closedHom f x = op x.1 • N.differential m := by
    conv_lhs => rw [h1]
    rw [map_smul, hm']
  rw [h2]
  show _ = N.differential (op x.1 • m) + op (dG Q x.1) • m
  rw [N.isCurvedDGRightModule.leibniz hm, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]; abel

section Kf

variable {N : Mdl (gam Q)}

/-- the right linear map on the arrow ideal that sends the arrow `e` to `n e` -/
noncomputable def Kf (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) : Gm Q →ₗ[ℂ] N :=
  liftLinear ℂ fun y => match y with
    | ⟨_, _, .nil⟩ => 0
    | ⟨a, _, .cons p e⟩ => op (ofPath ⟨a, _, p⟩ : Gm Q) • n _ _ e

variable (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N)

theorem Kf_nil (a : GinzburgQuiver Q) : Kf n (ofPath ⟨a, a, .nil⟩) = 0 := liftLinear_ofPath ℂ _ _

theorem Kf_cons {a j k : GinzburgQuiver Q} (p : Quiver.Path a j) (e : j ⟶ k) : Kf n (ofPath ⟨a, k, p.cons e⟩) = op (ofPath ⟨a, j, p⟩ : Gm Q) • n _ _ e := liftLinear_ofPath ℂ _ _

theorem Kf_arrow {j k : GinzburgQuiver Q} (e : j ⟶ k) (y : Gm Q) : Kf n (ofArrow e * y) = op (vertexIdempotent ℂ j * y) • n j k e := by
  induction y using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, mul_add, MulOpposite.op_add, add_smul]
  | single y c =>
    rw [single_eq_smul_ofPath, mul_smul_comm, map_smul, mul_smul_comm, op_smul, smul_assoc]
    congr 1
    obtain ⟨a, b, p⟩ := y
    by_cases hb : b = j
    · subst hb
      rw [ofArrow_mul_ofPath, Kf_cons, vertexIdempotent_mul_ofPath]
    · rw [vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hb), ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (by exact hb), map_zero, op_zero, zero_smul]

theorem Kf_smul {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) : ∀ b : Gm Q, Kf n (x * b) = op b • Kf n x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, k, e, rfl⟩ := hx
    intro b
    have h1 := Kf_arrow n e 1
    rw [mul_one, mul_one] at h1
    rw [h1, Kf_arrow, op_mul, mul_smul]
  | zero => intro b; rw [zero_mul, map_zero, smul_zero]
  | add x y _ _ hx hy => intro b; rw [add_mul, map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx =>
    intro b
    show Kf n (x * c.unop * b) = op b • Kf n (x * c.unop)
    rw [mul_assoc, hx, hx, op_mul, mul_smul]

theorem Kf_mem (hn : ∀ j k e, n j k e ∈ N.grading (ginzburgThreeDegree (Q := Q) e - 1)) {p : ℤ} {x : Gm Q} (hx : x ∈ Gr Q p) : Kf n x ∈ N.grading (p + -1) := by
  have h1 : Gr Q p ≤ (N.grading (p + -1)).comap (Kf n) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b, q⟩, hq, rfl⟩
    show Kf n (ofPath ⟨a, b, q⟩) ∈ N.grading (p + -1)
    cases q with
    | nil => rw [Kf_nil]; exact Submodule.zero_mem _
    | cons q e =>
      rw [Kf_cons]
      have hq' : (q.cons e).addWeight (ginzburgThreeDegree (Q := Q)) = p := hq
      rw [Quiver.Path.addWeight_cons] at hq'
      exact act_mem N (p := q.addWeight (ginzburgThreeDegree (Q := Q))) (by omega) (ofPath_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) ⟨a, _, q⟩) (hn _ _ e)
  exact h1 hx

end Kf

end Quiver

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem arrow_r {j k : GinzburgQuiver Q} (e : j ⟶ k) : (ofArrow e : Gm Q) * ei (Q := Q) j = ofArrow e := by
  rw [ofArrow_eq_ofPath]; exact ofPath_mul_vertexIdempotent (k := ℂ) e.toPath

theorem arrow_l (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (hk : k = i) : ei i * (ofArrow e : Gm Q) = ofArrow e := by
  have h1 : (vertexIdempotent ℂ k : Gm Q) * ofArrow e = ofArrow e := by rw [ofArrow_eq_ofPath]; exact vertexIdempotent_mul_ofPath (k := ℂ) e.toPath
  have h2 : ei i = vertexIdempotent ℂ k := congrArg (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) hk.symm
  rw [h2]; exact h1

theorem arrow_l0 (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (hk : k ≠ i) : ei i * (ofArrow e : Gm Q) = 0 := by
  rw [ofArrow_eq_ofPath]; exact vertexIdempotent_mul_ofPath_of_ne (k := ℂ) (Q := GinzburgQuiver Q) ⟨j, k, e.toPath⟩ (Ne.symm hk)

theorem ei_mul_mem (i : Q) {x : Gm Q} (hx : eps i x = 0) : ei i * x ∈ IU i :=
  ⟨by rw [← mul_assoc, ei_mul], by rw [map_mul, hx, mul_zero]⟩

/-- the element `e_i e` of `I_i`, for an arrow `e` -/
noncomputable def xe (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : Im i := ⟨ei i * ofArrow e, ei_mul_mem i (eps_arrow i e)⟩

/-- `I_i` lies in the right ideal of the arrows -/
theorem IU_le (i : Q) {x : Gm Q} (hx : x ∈ IU i) : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
  have h1 := gen x
  rwa [Finset.sum_eq_zero fun j _ => ?_, sub_zero] at h1
  by_cases hj : j = i
  · rw [hj, hx.2, zero_smul]
  · rw [← hx.1, map_mul, eps_ne hj, zero_mul, zero_smul]

/-- a right linear map on `I_i` that is 0 on the elements `e_i e`, `e` in the set `T` of arrows, is 0 on the right ideal of `T` -/
theorem I_ext (i : Q) {N : Type} [AddCommGroup N] [Module (Gm Q)ᵐᵒᵖ N] (F : IU i →ₗ[(Gm Q)ᵐᵒᵖ] N) {T : Set (Gm Q)}
    (hT : ∀ t ∈ T, ∃ ht : ei i * t ∈ IU i, F ⟨ei i * t, ht⟩ = 0) (x : IU i) (hx : x.1 ∈ Submodule.span (Gm Q)ᵐᵒᵖ T) : F x = 0 := by
  let L : Gm Q →ₗ[(Gm Q)ᵐᵒᵖ] Gm Q := { toFun := fun y => ei i * y, map_add' := mul_add _, map_smul' := fun c y => (mul_assoc _ _ _).symm }
  have h1 : Submodule.span (Gm Q)ᵐᵒᵖ T ≤ ((LinearMap.ker F).map (IU i).subtype).comap L := by
    refine Submodule.span_le.2 fun t ht => ?_
    obtain ⟨h2, h3⟩ := hT t ht
    exact ⟨⟨_, h2⟩, h3, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h1 hx
  have : y = x := Subtype.ext (hy'.trans x.2.1)
  exact this ▸ hy

section Kf

variable {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (hn : ∀ j k e, n j k e ∈ N.grading (ginzburgThreeDegree (Q := Q) e - 1))

/-- the right linear map of degree -1 on `I_i` with the values `n e` -/
noncomputable def KI (i : Q) : Cm (Im i) N :=
  ⟨{ toFun := fun x => Kf n x.1
     map_add' := fun x y => map_add _ _ _
     map_smul' := fun c x => Kf_smul n (IU_le i x.2) c.unop }, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => Kf_mem n hn hx)⟩

theorem Kf_congr {n' : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N} (h : ∀ j k e, dG Q (ofArrow e) = 0 → n' j k e = n j k e) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q))) : ∀ b, Kf n' (x * b) = Kf n (x * b) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, k, e, rfl, he⟩ := hx; intro b; rw [Kf_arrow, Kf_arrow, h j k e he]
  | zero => intro b; rw [zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => intro b; rw [add_mul, map_add, map_add, hx, hy]
  | smul c x _ hx => intro b; show Kf n' (x * c.unop * b) = Kf n (x * c.unop * b); rw [mul_assoc, hx]

end Kf

set_option maxHeartbeats 1000000 in
/-- `I_i` is K-projective -/
theorem kproj_I (i : Q) : KProj (gam Q) (Hof (Im i)) := by
  refine (kproj_iff _).2 fun N hN f => ?_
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
    · have h0 : (Im i).differential (xe i e) = 0 := Subtype.ext ((hxd e).trans (by rw [he, mul_zero]; rfl))
      obtain ⟨y, hy⟩ := hN (closedHom f (xe i e)) ((differential_closedHom f _).trans (by rw [h0, map_zero]))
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
      obtain ⟨y, hy⟩ := hN _ h0
      have h2 : Kf n1 ((Im i).differential (xe i e)).1 ∈ N.grading (ginzburgThreeDegree (Q := Q) e) := by
        have := Kf_mem n1 hn1 (show ((Im i).differential (xe i e)).1 ∈ Gr Q _ from (Im i).isCurvedDGRightModule.isHomogeneous.map_mem (hxg e))
        rwa [add_neg_cancel_right] at this
      obtain ⟨m, hm, hm'⟩ := hom_bnd N (sub_add_cancel _ 1) (Submodule.sub_mem _ (closedHom_mem f (hxg e)) h2) hy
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

/-- the inclusion `I_i → P_i` -/
noncomputable def incl (i : Q) : Cl (Im i) (Pm i) :=
  closedHomOf (M := Im i) (N := Pm i) (Submodule.inclusion (show IU i ≤ PU i from fun x hx => hx.1)) (fun p x hx => hx) fun x => rfl

theorem incl_apply (i : Q) (x : Im i) : (closedHom (incl i) x).1 = x.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := Im i) (N := Pm i) (Submodule.inclusion (show IU i ≤ PU i from fun x hx => hx.1)) (fun p x hx => hx) fun x => rfl) x)

noncomputable abbrev Sm (i : Q) : Mdl (gam Q) := cone (incl i)

theorem kproj_S (i : Q) : KProj (gam Q) (Hof (Sm i)) := kproj_cone _ (kproj_I i) (kproj_P i)

def IsSm (i : Q) (M : Mdl (gam Q)) : Prop :=
  ∃ x ∈ M.grading 0, M.differential x = 0 ∧ (∀ y, M.differential y ≠ x) ∧ (∀ z, M.differential z = 0 → ∃ (c : ℂ) (y : M), z = c • x + M.differential y) ∧
    ∃ y, op (ei i) • x = x + M.differential y

theorem fin_of_isSm {i : Q} {M : Mdl (gam Q)} (hM : IsSm i M) : FinCoh (gam Q) (Hof M) := by
  obtain ⟨x, -, -, -, h, -⟩ := hM
  refine (finCoh_iff (Hof M)).2 ⟨Submodule.span ℂ {x}, Submodule.fg_span_singleton x, fun z hz => ?_⟩
  obtain ⟨c, y, hy⟩ := h z hz
  exact ⟨c • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), y, hy⟩

/-- the generator `(0, e_i)` of the cohomology of `S_i` -/
noncomputable def x0 (i : Q) : Sm i := ((0, ⟨ei i, ei_mul i⟩) : Im i × Pm i)

theorem Sm_d (i : Q) (w : Im i) (u : Pm i) : (Sm i).differential ((w, u) : Im i × Pm i) = ((-(Im i).differential w, closedHom (incl i) w + (Pm i).differential u) : Im i × Pm i) :=
  cone_differential_apply (incl i) (w, u)

theorem x0_cyc (i : Q) : (Sm i).differential (x0 i) = 0 := by
  refine (Sm_d i _ _).trans (Prod.ext ?_ ?_)
  · show -(Im i).differential 0 = 0
    rw [map_zero, neg_zero]
  · show closedHom (incl i) 0 + (Pm i).differential _ = 0
    rw [map_zero, zero_add]; exact Subtype.ext (d_ei i)

/-- the augmentation `S_i → ℂ`, `(w, u) ↦ ε_i(u)`, is 0 on the boundaries -/
theorem eps_bnd (i : Q) (y : Sm i) : eps i ((Sm i).differential y : Im i × Pm i).2.1 = 0 := by
  obtain ⟨w, u⟩ := y
  rw [Sm_d]
  show eps i ((closedHom (incl i) w).1 + dG Q u.1) = 0
  rw [map_add, incl_apply, w.2.2, eps_d, add_zero]

theorem Sm_line (i : Q) {z : Sm i} (hz : (Sm i).differential z = 0) : ∃ (c : ℂ) (y : Sm i), z = c • x0 i + (Sm i).differential y := by
  obtain ⟨w, u⟩ := z
  have h1 := (Sm_d i w u).symm.trans hz
  have h2 : (Im i).differential w = 0 := by simpa using congrArg Prod.fst h1
  have h3 : w.1 + dG Q u.1 = 0 := (congrArg (· + dG Q u.1) (incl_apply i w)).symm.trans (congrArg Subtype.val (congrArg Prod.snd h1))
  let u' : Im i := ⟨u.1 - eps i u.1 • ei i, by rw [mul_sub, mul_smul_comm, ei_mul, show ei i * u.1 = u.1 from u.2], by rw [map_sub, map_smul, eps_self, smul_eq_mul, mul_one, sub_self]⟩
  refine ⟨eps i u.1, ((u', 0) : Im i × Pm i), ?_⟩
  refine Eq.trans ?_ (congrArg (fun t : Im i × Pm i => eps i u.1 • ((0, ⟨ei i, ei_mul i⟩) : Im i × Pm i) + t) (Sm_d i u' 0).symm)
  refine Prod.ext ?_ ?_
  · refine Subtype.ext ?_
    show w.1 = eps i u.1 • (0 : Gm Q) + -dG Q (u.1 - eps i u.1 • ei i)
    rw [map_sub, map_smul, d_ei, smul_zero, sub_zero, zero_add]; exact eq_neg_of_add_eq_zero_left h3
  · refine Subtype.ext ?_
    show u.1 = eps i u.1 • ei i + ((closedHom (incl i) u').1 + dG Q 0)
    rw [incl_apply, map_zero, add_zero]
    show u.1 = eps i u.1 • ei i + (u.1 - eps i u.1 • ei i)
    abel

theorem isSm_Sm (i : Q) : IsSm i (Sm i) := by
  refine ⟨x0 i, ?_, x0_cyc i, fun y hy => ?_, fun z hz => ?_, 0, ?_⟩
  · rw [cone_grading]; exact ⟨Submodule.zero_mem _, ei_mem i⟩
  · have := eps_bnd i y
    rw [hy] at this
    exact one_ne_zero ((eps_self i).symm.trans this)
  · exact Sm_line i hz
  · rw [map_zero, add_zero]
    refine Prod.ext ?_ ?_
    · exact smul_zero _
    · exact Subtype.ext (ei_mul i)

variable (Q) in
/-- the simple objects `S_i` of `D` -/
noncomputable def So (i : Q) : DQ Q := ⟨Hof (Sm i), fin_of_isSm (isSm_Sm i), kproj_S i⟩

/-- **(A)** existence -/
theorem isSimpleAt_So (i : Q) : IsSimpleAt i (So Q i) := isSm_Sm i

end Quiver

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Trunc

variable (E : Mdl (gam Q))

/-- the component of degree `p` -/
noncomputable abbrev dec (p : ℤ) (x : E) : E := (DirectSum.decompose E.grading x p : E)

theorem dec_smul {q : ℤ} {c : Gm Q} (hc : c ∈ Gr Q q) (p r : ℤ) (hr : p + q = r) (x : E) : dec E r (op c • x) = op c • dec E p x := by
  subst hr
  exact (DirectSum.map_decompose_shift E.grading E.grading { toFun := fun y => op c • y, map_zero' := smul_zero _, map_add' := smul_add _ } (· + q) (add_left_injective q)
    (fun p y hy => act_mem E (add_comm q p) hc hy) p x).symm

theorem dec_d (p : ℤ) (x : E) : E.differential (dec E p x) = dec E (p + 1) (E.differential x) := E.isCurvedDGRightModule.map_decompose p x

theorem dec_add (p : ℤ) (x y : E) : dec E p (x + y) = dec E p x + dec E p y := by
  unfold dec; rw [DirectSum.decompose_add]; rfl

theorem dec_zero (p : ℤ) : dec E p 0 = 0 := by
  unfold dec; rw [DirectSum.decompose_zero]; rfl

theorem dec_dec (p q : ℤ) (x : E) : dec E q (dec E p x) = if p = q then dec E p x else 0 := by
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same _ (SetLike.coe_mem _)
  · exact DirectSum.decompose_of_mem_ne _ (SetLike.coe_mem _) h

/-- the truncation `τ_{≤ 0} E` as a set of vectors -/
def TS (x : E) : Prop := (∀ p, 0 < p → dec E p x = 0) ∧ E.differential (dec E 0 x) = 0

theorem TS_add {x y : E} (hx : TS E x) (hy : TS E y) : TS E (x + y) :=
  ⟨fun p hp => by rw [dec_add, hx.1 p hp, hy.1 p hp, add_zero], by rw [dec_add, map_add, hx.2, hy.2, add_zero]⟩

theorem TS_zero : TS E 0 := ⟨fun p _ => dec_zero E p, by rw [dec_zero, map_zero]⟩

theorem TS_hom {q : ℤ} {c : Gm Q} (hc : c ∈ Gr Q q) {x : E} (hx : TS E x) : TS E (op c • x) := by
  rcases lt_or_ge 0 q with hq | hq
  · have h0 : op c • x = 0 := by rw [gr_pos hq hc]; exact zero_smul (Gm Q)ᵐᵒᵖ x
    rw [h0]; exact TS_zero E
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [dec_smul E hc (p - q) p (by omega), hx.1 _ (by omega), smul_zero]
  · rw [dec_smul E hc (-q) 0 (by omega)]
    rcases hq.lt_or_eq with hq | rfl
    · rw [hx.1 _ (by omega), smul_zero, map_zero]
    · have h1 : dG Q c = 0 := gr_pos (p := 0 + 1) (by norm_num) ((gam Q).map_mem hc)
      rw [E.isCurvedDGRightModule.leibniz_of_map_eq_zero _ h1, neg_zero, hx.2, smul_zero]

theorem TS_smul (c : Gm Q) {x : E} (hx : TS E x) : TS E (op c • x) := by
  classical
  have h1 : op c • x = ∑ q ∈ (DirectSum.decompose (Gr Q) c).support, op (DirectSum.decompose (Gr Q) c q : Gm Q) • x := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (Gr Q) c]
    rw [Finset.op_sum, Finset.sum_smul]
  rw [h1]
  exact Finset.sum_induction _ (TS E) (fun _ _ => TS_add E) (TS_zero E) fun q _ => TS_hom E (SetLike.coe_mem _) hx

/-- the truncation `τ_{≤ 0} E` as a right submodule -/
def TU : Submodule (Gm Q)ᵐᵒᵖ E where
  carrier := {x | TS E x}
  add_mem' := TS_add E
  zero_mem' := TS_zero E
  smul_mem' c x hx := TS_smul E c.unop hx

theorem TS_dec (q : ℤ) {x : E} (hx : TS E x) : TS E (dec E q x) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [dec_dec]; split_ifs with h
    · subst h; exact hx.1 _ hp
    · rfl
  · rw [dec_dec]; split_ifs with h
    · subst h; exact hx.2
    · exact map_zero _

theorem TS_d {x : E} (hx : TS E x) : TS E (E.differential x) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · have := dec_d E (p - 1) x
    rw [sub_add_cancel] at this
    rw [← this]
    rcases (show 0 ≤ p - 1 by omega).lt_or_eq with h | h
    · rw [hx.1 _ h, map_zero]
    · rw [← h]; exact hx.2
  · have := dec_d E (-1) x
    rw [neg_add_cancel] at this
    rw [← this, sq0]

noncomputable abbrev Tm : Mdl (gam Q) := sub E (TU E) (fun p x hx => TS_dec E p hx) fun x hx => TS_d E hx

/-- the inclusion `τ_{≤ 0} E → E` -/
noncomputable def Tι : Cl (Tm E) E := subι E (TU E) (fun p x hx => TS_dec E p hx) fun x hx => TS_d E hx

theorem Tι_apply (x : Tm E) : closedHom (Tι E) x = x.1 := subι_apply E (TU E) (fun p x hx => TS_dec E p hx) (fun x hx => TS_d E hx) x

theorem TS_low {p : ℤ} (hp : p < 0) {x : E} (hx : x ∈ E.grading p) : TS E x := by
  have h (q : ℤ) (hq : p ≠ q) : dec E q x = 0 := DirectSum.decompose_of_mem_ne _ hx hq
  exact ⟨fun q hq => h q (by omega), by rw [h 0 (by omega), map_zero]⟩

theorem TS_cyc {x : E} (hx : x ∈ E.grading 0) (hd : E.differential x = 0) : TS E x := by
  refine ⟨fun q hq => DirectSum.decompose_of_mem_ne _ hx (by omega), ?_⟩
  rw [show dec E 0 x = x from DirectSum.decompose_of_mem_same _ hx, hd]

/-- if the cohomology of `E` is 0 in the degrees `> 0`, then `τ_{≤ 0} E → E` is a quasi-isomorphism -/
theorem trunc_acyclic (htop : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) :
    Acyclic (gam Q) (Hof (cone (Tι E))) := by
  classical
  refine acyclic_cone _ (fun y hy => ?_) fun x hx w hw => ?_
  · suffices h : ∃ x : E, TS E x ∧ E.differential x = 0 ∧ ∃ w, y = x + E.differential w by
      obtain ⟨x, h1, h2, w, hw⟩ := h
      exact ⟨⟨x, h1⟩, Subtype.ext h2, w, by rw [Tι_apply]; exact hw⟩
    rw [← DirectSum.sum_support_decompose E.grading y]
    refine Finset.sum_induction _ (fun y => ∃ x : E, TS E x ∧ E.differential x = 0 ∧ ∃ w, y = x + E.differential w) ?_ ⟨0, TS_zero E, map_zero _, 0, by rw [map_zero, add_zero]⟩ fun p _ => ?_
    · rintro a b ⟨x, h1, h2, w, rfl⟩ ⟨x', h1', h2', w', rfl⟩
      exact ⟨x + x', TS_add E h1 h1', by rw [map_add, h2, h2', add_zero], w + w', by rw [map_add]; abel⟩
    · have h0 : E.differential (dec E p y) = 0 := by rw [dec_d, hy, dec_zero]
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · exact ⟨dec E p y, TS_low E hp (SetLike.coe_mem _), h0, 0, by rw [map_zero, add_zero]⟩
      · exact ⟨dec E 0 y, TS_cyc E (SetLike.coe_mem _) h0, h0, 0, by rw [map_zero, add_zero]⟩
      · obtain ⟨w, hw⟩ := htop p hp _ (SetLike.coe_mem _) h0
        exact ⟨0, TS_zero E, map_zero _, w, by rw [hw, zero_add]⟩
  · rw [Tι_apply] at hw
    suffices h : ∃ u : E, TS E u ∧ E.differential u = x.1 by
      obtain ⟨u, h1, h2⟩ := h
      exact ⟨⟨u, h1⟩, Subtype.ext h2⟩
    rw [← DirectSum.sum_support_decompose E.grading x.1]
    refine Finset.sum_induction _ (fun y => ∃ u : E, TS E u ∧ E.differential u = y) ?_ ⟨0, TS_zero E, map_zero _⟩ fun p hp => ?_
    · rintro a b ⟨u, h1, rfl⟩ ⟨u', h1', rfl⟩
      exact ⟨u + u', TS_add E h1 h1', map_add _ _ _⟩
    · have hp0 : p ≤ 0 := by
        by_contra hc
        exact (DFinsupp.mem_support_iff.1 hp) (Subtype.ext (x.2.1 p (not_le.1 hc)))
      refine ⟨dec E (p - 1) w, TS_low E (p := p - 1) (by omega) (SetLike.coe_mem _), ?_⟩
      rw [dec_d, sub_add_cancel, ← hw]

end Trunc

/-- the space of `ℂ_i` -/
def Cc (i : Q) : Type := ℂ

noncomputable instance (i : Q) : AddCommGroup (Cc i) := inferInstanceAs (AddCommGroup ℂ)

noncomputable instance (i : Q) : Module ℂ (Cc i) := inferInstanceAs (Module ℂ ℂ)

/-- the element `a` of `Γ` acts on `ℂ_i` by the number `ε_i(a)` -/
noncomputable instance (i : Q) : Module (Gm Q)ᵐᵒᵖ (Cc i) where
  smul c z := eps i c.unop • z
  one_smul z := show eps i 1 • z = z by rw [map_one, one_smul]
  mul_smul a b z := show eps i (b.unop * a.unop) • z = eps i a.unop • eps i b.unop • z by rw [map_mul, mul_comm, mul_smul]
  smul_zero a := smul_zero (eps i a.unop)
  smul_add a x y := smul_add (eps i a.unop) x y
  add_smul a b z := show eps i (a.unop + b.unop) • z = eps i a.unop • z + eps i b.unop • z by rw [map_add, add_smul]
  zero_smul z := show eps i 0 • z = 0 by rw [map_zero, zero_smul]

theorem Cc_smul (i : Q) (c : (Gm Q)ᵐᵒᵖ) (z : Cc i) : c • z = eps i c.unop • z := rfl

instance (i : Q) : IsScalarTower ℂ (Gm Q)ᵐᵒᵖ (Cc i) := ⟨fun r c z => show eps i (r • c.unop) • z = r • eps i c.unop • z by rw [map_smul, smul_assoc]⟩

/-- the pieces of `ℂ_i`: all of it in degree 0 -/
noncomputable def Cgr (i : Q) (p : ℤ) : Submodule ℂ (Cc i) := if p = 0 then ⊤ else ⊥

theorem Cgr_zero (i : Q) (x : Cc i) : x ∈ Cgr i 0 := by unfold Cgr; rw [ite_eq_left rfl]; exact Submodule.mem_top

theorem Cgr_ne (i : Q) {p : ℤ} (hp : p ≠ 0) {x : Cc i} (hx : x ∈ Cgr i p) : x = 0 := by
  unfold Cgr at hx; rwa [ite_eq_right hp, Submodule.mem_bot] at hx

noncomputable instance (i : Q) : DirectSum.Decomposition (Cgr i) where
  decompose' x := DirectSum.of (fun p => Cgr i p) 0 ⟨x, Cgr_zero i x⟩
  left_inv x := DirectSum.coeAddMonoidHom_of (Cgr i) 0 ⟨x, Cgr_zero i x⟩
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact map_zero (DirectSum.of (fun p => Cgr i p) 0)
    | of p x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hp : p = 0
      · subst hp; rfl
      · have h0 : x = 0 := Subtype.ext (Cgr_ne i hp x.2)
        rw [h0, map_zero]; exact map_zero (DirectSum.of (fun p => Cgr i p) 0)
    | add x y hx hy =>
      rw [map_add]
      conv_rhs => rw [← hx, ← hy]
      exact map_add (DirectSum.of (fun p => Cgr i p) 0) ⟨_, Cgr_zero i _⟩ ⟨_, Cgr_zero i _⟩

instance (i : Q) : SetLike.GradedSMul (InternalGrading.ofDecomposition (Gr Q)).opposite.piece (Cgr i) where
  smul_mem {p q a x} ha hx := by
    by_cases hq : q = 0
    · subst hq
      by_cases hp : p = 0
      · subst hp; exact Cgr_zero i _
      · have h1 : a.unop ∈ Gr Q p := by simpa using ((InternalGrading.ofDecomposition (Gr Q)).mem_opposite_piece_iff p a).1 ha
        have h2 : a • x = 0 := by rw [Cc_smul, eps_deg i hp h1, zero_smul]
        rw [h2]; exact Submodule.zero_mem _
    · rw [Cgr_ne i hq hx, smul_zero]; exact Submodule.zero_mem _

noncomputable abbrev Cs (i : Q) : Mdl (gam Q) where
  carrier := Cc i
  grading := Cgr i
  differential := 0
  isCurvedDGRightModule :=
    { isHomogeneous := LinearMap.isHomogeneous_zero _ _ _
      leibniz := fun {q x} hx a => by
        rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, zero_add, Cc_smul]
        exact ((congrArg (q.negOnePow • ·) ((congrArg (· • x) (eps_d i a)).trans (zero_smul ℂ x))).trans (smul_zero _)).symm
      sq_eq := fun x => by
        rw [LinearMap.zero_apply, op_zero, zero_smul] }

/-- the augmentation `S_i → ℂ_i` -/
noncomputable def aug (i : Q) : Cl (Sm i) (Cs i) :=
  closedHomOf (M := Sm i) (N := Cs i)
    { toFun := fun x => (eps i (x : Im i × Pm i).2.1 : ℂ)
      map_add' := fun x y => map_add (eps i) _ _
      map_smul' := fun c x => (map_mul (eps i) (x : Im i × Pm i).2.1 c.unop).trans (mul_comm _ _) }
    (fun p x hx => by
      rw [cone_grading] at hx
      by_cases hp : p = 0
      · subst hp; exact Cgr_zero i _
      · have h1 : eps i (x : Im i × Pm i).2.1 = 0 := eps_deg i hp hx.2
        exact (show eps i (x : Im i × Pm i).2.1 ∈ Cgr i p from h1 ▸ Submodule.zero_mem _))
    fun x => (eps_bnd i x).symm

theorem aug_apply (i : Q) (x : Sm i) : closedHom (aug i) x = (eps i (x : Im i × Pm i).2.1 : ℂ) := by
  unfold aug; exact LinearMap.congr_fun (closedHom_closedHomOf (M := Sm i) (N := Cs i) _ _ _) x

theorem aug_x0 (i : Q) : closedHom (aug i) (x0 i) = (1 : ℂ) := (aug_apply i _).trans (eps_self i)

theorem aug_acyclic (i : Q) : Acyclic (gam Q) (Hof (cone (aug i))) := by
  refine acyclic_cone _ (fun y _ => ⟨(show ℂ from y) • x0 i, ?_, 0, ?_⟩) fun x hx w hw => ?_
  · rw [map_smul, x0_cyc, smul_zero]
  · rw [map_zero, add_zero]
    have h1 : closedHom (aug i) ((show ℂ from y) • x0 i) = (show ℂ from y) • closedHom (aug i) (x0 i) := ((closedHom (aug i)).restrictScalars ℂ).map_smul _ _
    rw [h1, aug_x0]; exact (mul_one (show ℂ from y)).symm
  · obtain ⟨c, y, hy⟩ := Sm_line i hx
    have h1 : closedHom (aug i) x = (c : ℂ) := by
      rw [hy, map_add, show closedHom (aug i) ((Sm i).differential y) = 0 from (aug_apply i _).trans (eps_bnd i y), add_zero,
        show closedHom (aug i) (c • x0 i) = c • closedHom (aug i) (x0 i) from ((closedHom (aug i)).restrictScalars ℂ).map_smul _ _, aug_x0]
      exact mul_one c
    have h2 : c = 0 := h1.symm.trans hw
    exact ⟨y, by rw [hy, h2, zero_smul, zero_add]⟩

section Map

variable (E : Mdl (gam Q)) (i : Q) (φ : E →ₗ[ℂ] ℂ) (hφ : ∀ y, φ (E.differential y) = 0)
  (hq : ∀ (k : Q) (b : i ⟶ k), ∀ z ∈ E.grading 0, E.differential z = 0 → ∃ y, E.differential y = op (ei k) • z)

theorem op0 (x : E) : op (0 : Gm Q) • x = 0 := zero_smul (Gm Q)ᵐᵒᵖ x

theorem arrow_comm {j k : GinzburgQuiver Q} (e : j ⟶ k) (hj : j = i) : (ofArrow e : Gm Q) * ei i = ei (Q := Q) k * ofArrow e := by
  have h1 : ei i = vertexIdempotent ℂ j := congrArg (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) hj.symm
  rw [h1]; exact (arrow_r e).trans (arrow_l (Q := Q) k e rfl).symm

theorem arrow_r0 {j k : GinzburgQuiver Q} (e : j ⟶ k) (hj : j ≠ i) : (ofArrow e : Gm Q) * ei i = 0 := by
  rw [ofArrow_eq_ofPath]; exact ofPath_mul_vertexIdempotent_of_ne (k := ℂ) (Q := GinzburgQuiver Q) ⟨j, k, _⟩ (Ne.symm hj)

/-- the value of the map `τ_{≤ 0} E → ℂ_i`: `x ↦ φ(x_0 e_i)` -/
noncomputable def Fv (x : E) : ℂ := φ (op (ei i) • dec E 0 x)

include hφ hq in
theorem Fv_arrow {x : E} (hx : TS E x) : ∀ {j k : GinzburgQuiver Q} (b : j ⟶ k), Fv E i φ (op (ofArrow b : Gm Q) • x) = 0
  | j, k, .double (.inl a) => by
    have hb : (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) ∈ Gr Q 0 := by
      have := ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) (GinzburgHom.double (Sum.inl a))
      rwa [ginzburgThreeDegree_double_inl a] at this
    unfold Fv
    rw [show dec E 0 (op (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) • x) = _ from dec_smul E hb 0 0 (add_zero 0) x, ← mul_smul, ← op_mul]
    by_cases hj : j = i
    · obtain ⟨y, hy⟩ := hq k (hj ▸ a) _ (SetLike.coe_mem _) hx.2
      rw [show (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) * ei i = _ from arrow_comm i _ hj, op_mul, mul_smul, ← hy, ← E.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_double (Sum.inl a)), hφ]
    · rw [show (ofArrow (GinzburgHom.double (Sum.inl a)) : Gm Q) * ei i = 0 from arrow_r0 i _ hj, op0, map_zero]
  | j, k, .double (.inr a) => by
    have hb : (ofArrow (GinzburgHom.double (Sum.inr a)) : Gm Q) ∈ Gr Q (-1) := by
      have := ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) (GinzburgHom.double (Sum.inr a))
      rwa [ginzburgThreeDegree_double_inr a] at this
    unfold Fv
    rw [show dec E 0 (op (ofArrow (GinzburgHom.double (Sum.inr a)) : Gm Q) • x) = _ from dec_smul E hb 1 0 (by norm_num) x, hx.1 1 (by norm_num), smul_zero, smul_zero, map_zero]
  | _, _, .loop v => by
    unfold Fv
    rw [show dec E 0 (op (ofArrow (GinzburgHom.loop v) : Gm Q) • x) = _ from dec_smul E (loop_mem v) 2 0 (by norm_num) x, hx.1 2 (by norm_num), smul_zero, smul_zero, map_zero]

include hφ hq in
theorem Fv_smul (c : Gm Q) : ∀ x : E, TS E x → Fv E i φ (op c • x) = eps i c * Fv E i φ x := by
  classical
  have hc : c ∈ Algebra.adjoin ℂ (Set.range (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) ∪ Set.range fun e : Σ a b : GinzburgQuiver Q, a ⟶ b => ofArrow e.2.2) := by
    rw [adjoin_vertexIdempotents_union_arrows]; trivial
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    intro x hx
    rcases hc with ⟨j, rfl⟩ | ⟨⟨j, k, b⟩, rfl⟩
    · unfold Fv
      rw [show dec E 0 (op (vertexIdempotent ℂ j : Gm Q) • x) = _ from dec_smul E (ei_mem (Q := Q) j) 0 0 (add_zero 0) x, ← mul_smul, ← op_mul]
      by_cases hj : j = i
      · have h1 : (vertexIdempotent ℂ j : Gm Q) = ei i := congrArg (vertexIdempotent (Q := GinzburgQuiver Q) ℂ) hj
        have h2 : (vertexIdempotent ℂ j : Gm Q) * ei i = ei i := (congrArg (· * ei i) h1).trans (ei_mul i)
        have h3 : eps i (vertexIdempotent ℂ j) = 1 := (congrArg (eps i) h1).trans (eps_self i)
        rw [h2, h3, one_mul]
      · rw [show (vertexIdempotent ℂ j : Gm Q) * ei i = 0 from vertexIdempotent_mul_vertexIdempotent_of_ne hj, show eps i (vertexIdempotent ℂ j) = 0 from eps_ne (Q := Q) (Ne.symm hj), op0, map_zero, zero_mul]
    · exact (Fv_arrow E i φ hφ hq hx b).trans (by rw [show eps i (ofArrow b) = 0 from eps_arrow i b, zero_mul])
  | algebraMap r =>
    intro x hx
    have h1 : op (algebraMap ℂ (Gm Q) r) • x = r • x := by rw [Algebra.algebraMap_eq_smul_one, op_smul, smul_assoc, op_one, one_smul]
    have h2 : dec E 0 (r • x) = r • dec E 0 x := by unfold dec; rw [DirectSum.decompose_smul]; rfl
    rw [h1, AlgHom.commutes]
    unfold Fv
    rw [h2, smul_comm, map_smul]; rfl
  | add a b _ _ ha hb =>
    intro x hx
    have h1 : Fv E i φ (op a • x + op b • x) = Fv E i φ (op a • x) + Fv E i φ (op b • x) := by unfold Fv; rw [dec_add, smul_add, map_add]
    rw [MulOpposite.op_add, add_smul, h1, ha x hx, hb x hx, map_add, add_mul]
  | mul a b _ _ ha hb =>
    intro x hx
    rw [op_mul, mul_smul, hb _ (TS_smul E a hx), ha x hx, map_mul]; ring

include hφ in
theorem Fv_d (x : E) : Fv E i φ (E.differential x) = 0 := by
  unfold Fv
  have := dec_d E (-1) x
  rw [neg_add_cancel] at this
  rw [← this, ← E.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hφ]

theorem Fv_add (x y : E) : Fv E i φ (x + y) = Fv E i φ x + Fv E i φ y := by unfold Fv; rw [dec_add, smul_add, map_add]

/-- the closed map `τ_{≤ 0} E → ℂ_i` -/
noncomputable def Fm : Cl (Tm E) (Cs i) :=
  closedHomOf (M := Tm E) (N := Cs i)
    { toFun := fun x => (Fv E i φ x.1 : ℂ)
      map_add' := fun x y => Fv_add E i φ _ _
      map_smul' := fun c x => Fv_smul E i φ hφ hq c.unop x.1 x.2 }
    (fun p x hx => by
      by_cases hp : p = 0
      · subst hp; exact Cgr_zero i _
      · have h1 : Fv E i φ x.1 = 0 := by
          unfold Fv
          rw [show dec E 0 x.1 = 0 from DirectSum.decompose_of_mem_ne _ hx hp, smul_zero, map_zero]
        exact (show Fv E i φ x.1 ∈ Cgr i p from h1 ▸ Submodule.zero_mem _))
    fun x => (Fv_d E i φ hφ x.1).symm

theorem Fm_apply (x : Tm E) : closedHom (Fm E i φ hφ hq) x = Fv E i φ x.1 := by
  unfold Fm; exact LinearMap.congr_fun (closedHom_closedHomOf (M := Tm E) (N := Cs i) _ _ _) x

end Map

theorem map_simple (i : Q) {E : Mdl (gam Q)} (hE : KProj (gam Q) (Hof E)) (htop : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z)
    {z₀ : E} (h0 : z₀ ∈ E.grading 0) (hd : E.differential z₀ = 0) (hz : ∀ y, E.differential y ≠ op (ei i) • z₀)
    (hq : ∀ (k : Q) (b : i ⟶ k), ∀ z ∈ E.grading 0, E.differential z = 0 → ∃ y, E.differential y = op (ei k) • z) :
    ∃ g : Cl E (Sm i), ∀ y, (Sm i).differential y ≠ closedHom g z₀ := by
  obtain ⟨φ, hφ, h1⟩ : ∃ φ : E →ₗ[ℂ] ℂ, (∀ y, φ (E.differential y) = 0) ∧ φ (op (ei i) • z₀) ≠ 0 := by
    have h2 : (LinearMap.range E.differential).mkQ (op (ei i) • z₀) ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      rintro ⟨y, hy⟩; exact hz y hy
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ (E ⧸ LinearMap.range E.differential), ψ ((LinearMap.range E.differential).mkQ (op (ei i) • z₀)) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h2 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hc)
    refine ⟨ψ.comp (LinearMap.range E.differential).mkQ, fun y => ?_, hψ⟩
    have h3 : (LinearMap.range E.differential).mkQ (E.differential y) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩
    rw [LinearMap.comp_apply, h3, map_zero]
  obtain ⟨r, hr⟩ := lift (Tι E) (trunc_acyclic E htop) hE (𝟙 _)
  obtain ⟨g, hg⟩ := lift (aug i) (aug_acyclic i) hE (r ≫ Fm E i φ hφ hq)
  refine ⟨g, fun y hy => h1 ?_⟩
  obtain ⟨y1, hy1⟩ := hm_eq hr hd
  obtain ⟨y2, hy2⟩ := hm_eq hg hd
  rw [closedHom_comp, closedHom_id, LinearMap.comp_apply, LinearMap.id_apply, Tι_apply] at hy1
  rw [closedHom_comp, closedHom_comp, LinearMap.comp_apply, LinearMap.comp_apply, ← hy, Fm_apply, hy1, Fv_add, Fv_d E i φ hφ, add_zero,
    show closedHom (aug i) ((Sm i).differential y) = 0 from (aug_apply i _).trans (eps_bnd i y)] at hy2
  have h4 : (0 : ℂ) = Fv E i φ z₀ := hy2.trans (add_zero _)
  rw [h4]; unfold Fv
  rw [show dec E 0 z₀ = z₀ from DirectSum.decompose_of_mem_same _ h0]

end Quiver

end SIMPLES

end

section

namespace SIMPLES

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra

section Add

open scoped ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem isAddG_of {f : C → ℂ} (hf : IsAdd f) : IsAddG f := hf

variable {G : Type w} [AddCommGroup G] {f : C → G} (hf : IsAddG f)

include hf

theorem add_zero' {X : C} (hX : IsZero X) : f X = 0 := by
  have h : Triangle.mk (𝟙 X) (0 : X ⟶ X) 0 ∈ distTriang C := (Triangle.distinguished_iff_of_isZero₃ _ hX).2 (by dsimp; infer_instance)
  have := hf _ h
  dsimp at this
  exact (left_eq_add.1 this)

theorem add_iso {X Y : C} (i : X ≅ Y) : f X = f Y := by
  have h : Triangle.mk i.hom (0 : Y ⟶ (0 : C)) 0 ∈ distTriang C := (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance)
  have := hf _ h
  dsimp at this
  rw [this, add_zero' hf (isZero_zero C), add_zero]

theorem add_shift1 (X : C) : f (X⟦(1 : ℤ)⟧) = -f X := by
  have h1 : f (0 : C) = f X + f (X⟦(1 : ℤ)⟧) := hf _ (rot_of_distTriang _ (contractible_distinguished X))
  rw [add_zero' hf (isZero_zero C)] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem add_shift (n : ℤ) : ∀ X : C, f (X⟦n⟧) = 0 ↔ f X = 0 := by
  have step (n : ℤ) (X : C) : f (X⟦n + 1⟧) = 0 ↔ f (X⟦n⟧) = 0 := by
    rw [add_iso hf ((shiftFunctorAdd C n 1).app X)]
    show f (X⟦n⟧⟦(1 : ℤ)⟧) = 0 ↔ _
    rw [add_shift1 hf, neg_eq_zero]
  induction n using Int.induction_on with
  | zero => intro X; rw [add_iso hf ((shiftFunctorZero C ℤ).app X)]; rfl
  | succ i hi => intro X; rw [step, hi]
  | pred i hi => intro X; rw [← hi X, ← step, sub_add_cancel]

end Add

section Quiver

universe w

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

theorem iso_of_cone {M N : Mdl h} (f : Cl M N) (hM : KProj h (Hof M)) (hN : KProj h (Hof N)) (hA : Acyclic h (Hof (cone f))) : IsIso (Hm f) :=
  (Triangle.isZero₃_iff_isIso₁ _ (coneTriangle_distinguished f)).1 (isZero_of (kproj_cone f hM hN) hA)

theorem finrank_shift (M : Mdl h) (n : ℤ) : Module.finrank ℂ (Coh (h := h) (M.shift n)) = Module.finrank ℂ (Coh M) := by
  have key : ∀ K K' R R' : Submodule ℂ M, K = K' → R = R' → Module.finrank ℂ (K ⧸ R.comap K.subtype) = Module.finrank ℂ (K' ⧸ R'.comap K'.subtype) := by
    rintro _ _ _ _ rfl rfl; rfl
  refine key (LinearMap.ker (M.shift n).differential) (LinearMap.ker M.differential) (LinearMap.range (M.shift n).differential) (LinearMap.range M.differential) ?_ ?_
  · refine le_antisymm (fun x hx => cyc_shift M n x hx) fun x hx => ?_
    have h1 : (M.shift n).differential x = n.negOnePow • M.differential x := shift_differential_apply M n x
    rw [LinearMap.mem_ker] at hx ⊢
    rw [h1, hx, smul_zero]
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨((n.negOnePow : ℤˣ) : ℤ) • y, (sgn M n y).symm⟩
    · rintro _ ⟨y, rfl⟩
      exact bnd_shift M n y

theorem dq_iso {X Y : D h} (e : X.obj ≅ Y.obj) : Nonempty (X ≅ Y) := ⟨ObjectProperty.isoMk _ e⟩

theorem dq_zero {X : D h} (hX : IsZero X.obj) : IsZero X :=
  (IsZero.iff_id_eq_zero _).2 ((FinCoh h ⊓ KProj h).ι.map_injective (hX.eq_of_src _ _))

noncomputable abbrev ofM (M : Mdl h) (hf : FinCoh h (Hof M)) (hk : KProj h (Hof M)) : D h := ⟨Hof M, hf, hk⟩

theorem add_cone {G : Type w} [AddCommGroup G] {f : D h → G} (hf : IsAddG f) {M N : Mdl h} (g : Cl M N) (m1 : FinCoh h (Hof M)) (m2 : KProj h (Hof M)) (n1 : FinCoh h (Hof N)) (n2 : KProj h (Hof N)) :
    f (ofM N n1 n2) = f (ofM M m1 m2) + f (ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2)) := by
  obtain ⟨G, hG⟩ := (FinCoh h ⊓ KProj h).ι.map_surjective (X := ofM M m1 m2) (Y := ofM N n1 n2) (Hm g)
  obtain ⟨Z, G2, G3, hT⟩ := distinguished_cocone_triangle G
  have h2 := (FinCoh h ⊓ KProj h).ι.map_distinguished (Triangle.mk G G2 G3) hT
  have e : Z.obj ≅ Hof (cone g) := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h2 (coneTriangle_distinguished g) (Iso.refl _) (Iso.refl _) (by
    show (FinCoh h ⊓ KProj h).ι.map G ≫ 𝟙 _ = 𝟙 _ ≫ Hm g
    rw [hG]; exact (Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨e'⟩ := dq_iso (X := Z) (Y := ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2)) e
  rw [← add_iso hf e']
  exact hf _ hT

theorem fin_shift {M : Mdl h} (hM : FinCoh h (Hof M)) (n : ℤ) : FinCoh h (Hof (M.shift n)) := (FinCoh h).le_shift n _ hM

theorem kproj_shift {M : Mdl h} (hM : KProj h (Hof M)) (n : ℤ) : KProj h (Hof (M.shift n)) := (KProj h).le_shift n _ hM

theorem add_ofM_shift {G : Type w} [AddCommGroup G] {f : D h → G} (hf : IsAddG f) {M : Mdl h} (m1 : FinCoh h (Hof M)) (m2 : KProj h (Hof M)) (n : ℤ) :
    f (ofM (M.shift n) (fin_shift m1 n) (kproj_shift m2 n)) = 0 ↔ f (ofM M m1 m2) = 0 := by
  obtain ⟨e⟩ := dq_iso (X := (ofM M m1 m2)⟦n⟧) (Y := ofM (M.shift n) (fin_shift m1 n) (kproj_shift m2 n)) (((FinCoh h ⊓ KProj h).ι.commShiftIso n).app (ofM M m1 m2))
  rw [← add_iso hf e, add_shift hf]

end Gen

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem d_op (M : Mdl (gam Q)) (i : Q) (x : M) : M.differential (op (ei i) • x) = op (ei i) • M.differential x :=
  M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i)

theorem ei_ne {i k : Q} (h : i ≠ k) : ei i * ei k = 0 := vertexIdempotent_mul_vertexIdempotent_of_ne (k := ℂ) (Q := GinzburgQuiver Q) h

theorem simple_iso {i : Q} (hl : IsEmpty (i ⟶ i)) {M : Mdl (gam Q)} (hM : IsSm i M) (hK : KProj (gam Q) (Hof M)) : ∃ g : Cl M (Sm i), IsIso (Hm g) := by
  obtain ⟨x, hx0, hx, hxn, hline, y0, hy0⟩ := hM
  have hx1 : op (ei i) • x = x + M.differential y0 := hy0
  obtain ⟨g, hg⟩ := map_simple i hK (fun p hp z hz hdz => by
      obtain ⟨c, y, hy⟩ := hline z hdz
      refine ⟨dec M (p - 1) y, ?_⟩
      have h1 : dec M p z = z := DirectSum.decompose_of_mem_same _ hz
      rw [dec_d, sub_add_cancel, ← h1, hy, dec_add, show dec M p (c • x) = 0 from DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ c hx0) (by omega), zero_add]) hx0 hx
    (fun y hy => hxn (y - y0) (by rw [map_sub, hy, hx1]; abel))
    (fun k b z _ hdz => by
      have hk : i ≠ k := fun h => hl.elim (h ▸ b)
      obtain ⟨c, y, hy⟩ := hline z hdz
      refine ⟨op (ei k) • y - c • op (ei k) • y0, ?_⟩
      have h1 : op (ei k) • op (ei i) • x = 0 := by rw [← mul_smul, ← op_mul, ei_ne hk]; exact op0 M x
      have h2 : op (ei k) • x = -(op (ei k) • M.differential y0) := by
        rw [hx1, smul_add] at h1; exact eq_neg_of_add_eq_zero_left h1
      rw [hy, smul_add, smul_comm (op (ei k)) c x, h2, map_sub, d_op, show M.differential (c • op (ei k) • y0) = c • M.differential (op (ei k) • y0) from M.differential.map_smul c _, d_op, smul_neg]; abel)
  refine ⟨g, iso_of_cone g hK (kproj_S i) (acyclic_cone g (fun s hs => ?_) fun z hz w hw => ?_)⟩
  · obtain ⟨c, y, hy⟩ := Sm_line i hs
    obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g x) (by rw [differential_closedHom, hx, map_zero])
    have hc : c' ≠ 0 := by
      rintro rfl
      exact hg y' (by rw [hy', zero_smul, zero_add])
    refine ⟨(c / c') • x, by rw [map_smul, hx, smul_zero], y - (c / c') • y', ?_⟩
    rw [show closedHom g ((c / c') • x) = (c / c') • closedHom g x from ((closedHom g).restrictScalars ℂ).map_smul _ _, hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]
    abel
  · obtain ⟨c, y, hy⟩ := hline z hz
    have h1 : c • closedHom g x = (Sm i).differential (w - closedHom g y) := by
      rw [map_sub, differential_closedHom, ← hw, hy, map_add, show closedHom g (c • x) = c • closedHom g x from ((closedHom g).restrictScalars ℂ).map_smul _ _]; abel
    have hc : c = 0 := by
      by_contra hc
      exact hg (c⁻¹ • (w - closedHom g y)) (by rw [map_smul, ← h1, smul_smul, inv_mul_cancel₀ hc, one_smul])
    exact ⟨y, by rw [hy, hc, zero_smul, zero_add]⟩

/-- **(B)** uniqueness -/
theorem simple_unique {i : Q} (hl : IsEmpty (i ⟶ i)) {S S' : DQ Q} (h : IsSimpleAt i S) (h' : IsSimpleAt i S') : Nonempty (S ≅ S') := by
  obtain ⟨g, hg⟩ := simple_iso hl (M := S.obj.obj) h S.property.2
  obtain ⟨g', hg'⟩ := simple_iso hl (M := S'.obj.obj) h' S'.property.2
  exact dq_iso (X := S) (Y := S') ((asIso (Hm g)).trans (asIso (Hm g')).symm)

/-- the top degree of the cohomology -/
theorem exists_top (M : Mdl (gam Q)) (hM : FinCoh (gam Q) (Hof M)) (h0 : Module.finrank ℂ (Coh M) ≠ 0) :
    ∃ n, (∃ z ∈ M.grading n, M.differential z = 0 ∧ ∀ y, M.differential y ≠ z) ∧ ∀ p, n < p → ∀ z ∈ M.grading p, M.differential z = 0 → ∃ y, M.differential y = z := by
  classical
  have : Module.Finite ℂ (Coh M) := hM
  obtain ⟨V, ⟨s, rfl⟩, hz⟩ := (fin_iff M).1 hM
  have hb (x : M) : ∃ N, ∀ p, N < p → dec M p x = 0 := by
    obtain ⟨N, hN⟩ := (DirectSum.decompose M.grading x).support.exists_le
    refine ⟨N, fun p hp => ?_⟩
    by_contra hc
    exact absurd (hN p (DFinsupp.mem_support_iff.2 fun h => hc (congrArg Subtype.val h))) (not_le.2 hp)
  choose N hN using hb
  obtain ⟨b, hb⟩ := (s.image N).exists_le
  have hV : ∀ v ∈ Submodule.span ℂ (s : Set M), ∀ p, b < p → dec M p v = 0 := fun v hv p hp => by
    induction hv using Submodule.span_induction with
    | mem x hx => exact hN x p ((hb _ (Finset.mem_image_of_mem _ hx)).trans_lt hp)
    | zero => exact dec_zero M p
    | add x y _ _ hx hy => rw [dec_add, hx, hy, add_zero]
    | smul c x _ hx => unfold dec at hx ⊢; rw [DirectSum.decompose_smul]; exact (congrArg (c • ·) hx).trans (smul_zero c)
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ z ∈ M.grading n, M.differential z = 0 ∧ ∀ y, M.differential y ≠ z) ⟨b, fun p ⟨z, h1, h2, h3⟩ => by
      by_contra hc
      obtain ⟨v, hv, y, hy⟩ := hz z h2
      refine h3 (dec M (p - 1) y) ?_
      have h4 : dec M p z = z := DirectSum.decompose_of_mem_same _ h1
      rw [dec_d, sub_add_cancel, ← h4, hy, dec_add, hV v hv p (not_le.1 hc), zero_add]⟩ (by
      obtain ⟨x, hx, hx'⟩ := finrank_pos h0
      by_contra hc
      push Not at hc
      have h1 : ∃ y, M.differential y = x := by
        rw [← DirectSum.sum_support_decompose M.grading x]
        refine Finset.sum_induction _ (fun x => ∃ y, M.differential y = x) ?_ ⟨0, map_zero _⟩ fun p _ => hc p _ (SetLike.coe_mem _) (by rw [dec_d, hx, dec_zero])
        rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
        exact ⟨y + y', map_add _ _ _⟩
      exact hx' _ h1.choose_spec)
  refine ⟨n, hn, fun p hp z h1 h2 => ?_⟩
  by_contra hc
  push Not at hc
  exact absurd (hmax p ⟨z, h1, h2, hc⟩) (not_le.2 hp)

/-- in a finite quiver without oriented circles each non-empty set `U` of nodes has a node without arrows to `U` -/
theorem exists_sink (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {U : Set Q} (hU : U.Nonempty) : ∃ i ∈ U, ∀ k, (i ⟶ k) → k ∉ U := by
  let r (k i : Q) : Prop := ∃ p : Quiver.Path i k, 0 < p.length
  have h1 : IsTrans Q r := ⟨fun a b c ⟨p, hp⟩ ⟨q, hq⟩ => ⟨q.comp p, by rw [Quiver.Path.length_comp]; omega⟩⟩
  have h2 : Std.Irrefl r := ⟨fun a ⟨p, hp⟩ => by rw [hQ a p] at hp; omega⟩
  have h3 : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨i, hi, hm⟩ := h3.has_min U hU
  exact ⟨i, hi, fun k b hk => hm k hk ⟨b.toPath, by simp⟩⟩

theorem sum_ei : (1 : Gm Q) = ∑ j : Q, ei j := by
  let _ : Fintype (GinzburgQuiver Q) := ‹Fintype Q›
  exact one_def (k := ℂ) (Q := GinzburgQuiver Q)

theorem gen_step (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {G : Type w} [AddCommGroup G] {f : DQ Q → G} (hf : IsAddG f) (h0 : ∀ i, f (So Q i) = 0) (m : ℕ)
    (ih : ∀ m' < m, ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m' → f (ofM M m1 m2) = 0)
    {E : Mdl (gam Q)} (e1 : FinCoh (gam Q) (Hof E)) (e2 : KProj (gam Q) (Hof E)) (hE0 : Module.finrank ℂ (Coh E) = m) {z : E} (hEz : z ∈ E.grading 0) (hEd : E.differential z = 0)
    (hEn : ∀ y, E.differential y ≠ z) (hEt : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) : f (ofM E e1 e2) = 0 := by
  classical
  have : Module.Finite ℂ (Coh E) := e1
  obtain ⟨i, ⟨z0, hz0, hdz0, hz0n⟩, hi⟩ := exists_sink hQ (U := {i | ∃ z ∈ E.grading 0, E.differential z = 0 ∧ ∀ y, E.differential y ≠ op (ei i) • z}) (by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hc
    have h2 : ∀ j, ∃ y, E.differential y = op (ei j) • z := fun j => by
      have := hc j
      by_contra h3
      push Not at h3
      exact this ⟨z, hEz, hEd, h3⟩
    choose y hy using h2
    refine hEn (∑ j, y j) ?_
    rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, ← Finset.sum_smul, ← Finset.op_sum, ← sum_ei, op_one, one_smul])
  obtain ⟨g, hg⟩ := map_simple i e2 hEt hz0 hdz0 hz0n (fun k b z hz hdz => by
    by_contra h3
    push Not at h3
    exact hi k b ⟨z, hz, hdz, h3⟩)
  obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g z0) (by rw [differential_closedHom, hdz0, map_zero])
  have hc : c' ≠ 0 := by
    rintro rfl
    exact hg y' (by rw [hy', zero_smul, zero_add])
  obtain ⟨-, hlt⟩ := cone_lt g hdz0 hg (fun s hs => by
    obtain ⟨c, y, hy⟩ := Sm_line i hs
    refine ⟨c / c', y - (c / c') • y', ?_⟩
    rw [hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]; abel)
  have h4 := ih _ (hE0 ▸ hlt) (cone g) (cone_fin g e1 (fin_of_isSm (isSm_Sm i))) (kproj_cone g e2 (kproj_S i)) rfl
  have h5 := add_cone hf g e1 e2 (fin_of_isSm (isSm_Sm i)) (kproj_S i)
  rw [h4, add_zero] at h5
  exact h5.symm.trans (h0 i)

theorem gen_aux (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {G : Type w} [AddCommGroup G] {f : DQ Q → G} (hf : IsAddG f) (h0 : ∀ i, f (So Q i) = 0) (m : ℕ) :
    ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m → f (ofM M m1 m2) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M m1 m2 hm
    have : Module.Finite ℂ (Coh M) := m1
    by_cases h1 : Module.finrank ℂ (Coh M) = 0
    · exact add_zero' hf (dq_zero (X := ofM M m1 m2) (isZero_of m2 (acyclic_of_finrank h1)))
    obtain ⟨n, ⟨z, hz, hdz, hzn⟩, htop⟩ := exists_top M m1 h1
    rw [← add_ofM_shift hf m1 m2 n]
    refine gen_step hQ hf h0 m ih (E := M.shift n) (z := z) (fin_shift m1 n) (kproj_shift m2 n) ((finrank_shift M n).trans hm) ?_ ?_ ?_ ?_
    · rw [shift_grading, zero_add]; exact hz
    · exact (shift_differential_apply M n z).trans (by rw [hdz, smul_zero])
    · exact fun y hy => hzn (((n.negOnePow : ℤˣ) : ℤ) • y) ((sgn M n y).symm.trans hy)
    · intro p hp z hz hdz
      rw [shift_grading] at hz
      obtain ⟨y, hy⟩ := htop (p + n) (by omega) z hz (cyc_shift M n z hdz)
      obtain ⟨y', hy'⟩ := bnd_shift M n y
      exact ⟨y', hy'.trans hy⟩

/-- **(C)** generation -/
theorem k0gen (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (S : Q → DQ Q) (hS : IsSimples S) (G : Type w) [AddCommGroup G] (f : DQ Q → G) (hf : IsAddG f) (h0 : ∀ i, f (S i) = 0) (E : DQ Q) : f E = 0 := by
  refine gen_aux hQ hf (fun i => ?_) _ E.obj.obj E.property.1 E.property.2 rfl
  obtain ⟨e⟩ := simple_unique (i := i) ⟨fun b => absurd (hQ i b.toPath) (by simp)⟩ (hS i) (isSimpleAt_So i)
  rw [← add_iso hf e, h0 i]

theorem k0genC (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (S : Q → DQ Q) (hS : IsSimples S) : K0Gen S := by
  intro f hf h0 E
  exact k0gen hQ S hS ℂ f (isAddG_of hf) h0 E

/-- an orientation of a forest, with at most one arrow between two nodes, has no oriented circle -/
theorem no_circle {G : SimpleGraph Q} (hG : G.IsAcyclic) (h1 : ∀ i j : Q, (i ⟶ j) → G.Adj i j) (h2 : ∀ i j : Q, (i ⟶ j) → IsEmpty (j ⟶ i)) (i : Q) (p : Quiver.Path i i) : p.length = 0 := by
  cases p with
  | nil => rfl
  | @cons k _ p e =>
    exfalso
    have key : ∀ l, Quiver.Path i l → (G.deleteEdges {s(k, i)}).Reachable i l := fun l q => by
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons l m q a ih =>
        by_cases hs : s(l, m) = s(k, i)
        · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact SimpleGraph.Reachable.refl _
          · exact ((h2 _ _ e).false a).elim
        · refine ih.trans (SimpleGraph.Adj.reachable ?_)
          exact SimpleGraph.deleteEdges_adj.2 ⟨h1 _ _ a, fun h => hs h⟩
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG (h1 _ _ e)
    exact SimpleGraph.isBridge_iff.1 hb (key k p).symm

theorem orient_no_circle {W : Type} [Group W] [Finite W] {M : CoxeterMatrix Q} (cs : CoxeterSystem M W) (hO : VIII10C.IsOrient M) (i : Q) (p : Quiver.Path i i) : p.length = 0 := by
  have h3 : ∀ i j : Q, (i ⟶ j) → M i j = 3 ∧ IsEmpty (j ⟶ i) := fun i j a => by
    have h4 := hO i j
    have h5 : 0 < Fintype.card (i ⟶ j) := Fintype.card_pos_iff.2 ⟨a⟩
    split_ifs at h4 with h6
    · exact ⟨h6, Fintype.card_eq_zero_iff.1 (by omega)⟩
    · omega
  refine no_circle (F16.Glue.coxeterGraph_isAcyclic cs) (fun i j a => ?_) (fun i j a => (h3 i j a).2) i p
  have h7 := (h3 i j a).1
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl (by rw [h7]; decide)⟩
  rintro rfl
  rw [M.diagonal] at h7; omega

end Quiver

end SIMPLES

end

theorem SIMPLES.unitProof_SIMPLES : SIMPLES.UNIT_SIMPLES := by
  refine ⟨fun B _ _ _ i => ⟨_, SIMPLES.isSimpleAt_So i⟩, fun B _ _ _ i hl S S' h h' => SIMPLES.simple_unique hl h h', fun B _ _ _ hQ S hS => ⟨SIMPLES.k0genC hQ S hS, SIMPLES.k0gen hQ S hS⟩, ?_⟩
  intro B W _ _ M _ _ cs _ _ hO
  have hQ : ∀ (i : B) (p : Quiver.Path i i), p.length = 0 := SIMPLES.orient_no_circle cs hO
  exact ⟨⟨fun i => SIMPLES.So B i, fun i => SIMPLES.isSimpleAt_So i⟩, fun S S' h h' i => SIMPLES.simple_unique ⟨fun b => absurd (hQ i b.toPath) (by simp)⟩ (h i) (h' i), fun S hS => ⟨SIMPLES.k0genC hQ S hS, SIMPLES.k0gen hQ S hS⟩⟩
