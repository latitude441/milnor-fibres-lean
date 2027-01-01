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
import all Library.ThirdParty.RepresentationTheory.Quiver.FirstArrow
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Cyclic.Derivative
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Derivation
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Grading
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Map
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.TrivialCoeff
import all Library.ThirdParty.RepresentationTheory.Quiver.Preprojective.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.Symmetrify
public import Library.MilnorTools.FamAt

@[expose] public section

/-!
# The inverse of the tensor product with the ideal is the spherical twist

HAND PROOF. The file proves `isTwist_So`. The hypotheses are the basis statement for the maps from the simple module S = S_i, the full faithfulness of the inclusion of the derived category, the family of functors, and that the quiver has no loop at i. Let J be the ideal of the node i.
(1) Closed maps from S to a shift of MJ are closed maps from the opposite shift of S to MJ with the same values. Homotopies correspond up to sign (`tr1`, `tr2`). So the basis statement holds for all shifts (`betN_of`).
(2) An element x of M with dx in MJ gives a map κ(x) from a shift of S to the cone of the inclusion MJ → M (`kap`). Its projection to MJ[1] is the shift of the basis map of x (`kap_proj`).
(3) Let X be a finite sum of objects T_p, each with cohomology spanned by one class t_p. A map from X to C that carries the t_p to a basis of the cohomology of C is an isomorphism: its cone has no cohomology (`iso_crit`). A cocycle of the cone in (2) is given by its component in M (`coc_ext`), so the maps κ(x) of a basis satisfy this (`ho_iso`).
(4) So the finite sum of shifts of S is the third object of the triangle of MJ → M. Rotate this triangle to get X → MJ → M → X[1], where the first map on each summand is the basis map (`asm`). Lift it along the fully faithful inclusion (`lift_clause`).
(5) The isomorphism of E with the tensor product of its inverse image and J, followed by the inclusion, is natural in E (`etaOf`). With (4) this is the triangle of the spherical twist for each E (`clause_of`), which proves the theorem.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable (I : DGI 𝒜 d)

/-- a closed map `S → (M[-n]) J` is a closed map `S[n] → M J` with the same values -/
theorem tr1 (S M : Mdl h) (n : ℤ) (f : Cl S (GM (h := h) I (M.shift (-n)))) : ∃ g : Cl (S.shift n) (GM I M), ∀ x : S, (closedHom g x).1 = (closedHom f x).1 := by
  have hd : ∀ x : S.shift n, (GM I M).differential ((closedHom f : S →ₗ[Aᵐᵒᵖ] UJ I M) x) = (closedHom f : S →ₗ[Aᵐᵒᵖ] UJ I M) ((S.shift n).differential x) := fun x => by
    refine Subtype.ext ?_
    have h1 : (M.shift (-n)).differential (closedHom f x).1 = (closedHom f (S.differential x)).1 := congrArg Subtype.val (differential_closedHom f x)
    rw [shift_differential_apply, Int.negOnePow_neg] at h1
    have h2 : (S.shift n).differential x = n.negOnePow • S.differential x := shift_differential_apply S n x
    have h3 : closedHom f (n.negOnePow • S.differential x) = n.negOnePow • closedHom f (S.differential x) := by
      rw [Units.smul_def, Units.smul_def, map_zsmul]
    show M.differential (closedHom f x).1 = (closedHom f ((S.shift n).differential x)).1
    rw [h2, h3]
    show M.differential (closedHom f x).1 = n.negOnePow • (closedHom f (S.differential x)).1
    rw [← h1, smul_smul, Int.units_mul_self, one_smul]
  refine ⟨closedHomOf (M := S.shift n) (N := GM I M) (closedHom f : S →ₗ[Aᵐᵒᵖ] UJ I M) (fun p x hx => ?_) hd, fun x => ?_⟩
  · rw [shift_grading] at hx
    have h1 : (closedHom f x).1 ∈ (M.shift (-n)).grading (p + n) := closedHom_mem f hx
    rw [shift_grading, add_neg_cancel_right] at h1
    exact h1
  · exact congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := S.shift n) (N := GM I M) _ _ _) x)

/-- the converse of `tr1` -/
theorem tr2 (S M : Mdl h) (n : ℤ) (g : Cl (S.shift n) (GM I M)) : ∃ f : Cl S (GM (h := h) I (M.shift (-n))), ∀ x : S, (closedHom g x).1 = (closedHom f x).1 := by
  have hd : ∀ x : S, (GM (h := h) I (M.shift (-n))).differential ((closedHom g : S →ₗ[Aᵐᵒᵖ] UJ I M) x) = (closedHom g : S →ₗ[Aᵐᵒᵖ] UJ I M) (S.differential x) := fun x => by
    refine Subtype.ext ?_
    have h1 : M.differential (closedHom g x).1 = (closedHom g ((S.shift n).differential x)).1 := congrArg Subtype.val (differential_closedHom g x)
    have h2 : (S.shift n).differential x = n.negOnePow • S.differential x := shift_differential_apply S n x
    have h3 : closedHom g (n.negOnePow • S.differential x : S) = n.negOnePow • closedHom g (S.differential x : S) := by
      rw [Units.smul_def, Units.smul_def]; exact map_zsmul (closedHom g) _ _
    show (M.shift (-n)).differential (closedHom g x).1 = (closedHom g (S.differential x)).1
    rw [shift_differential_apply, Int.negOnePow_neg, h1, h2, h3]
    show n.negOnePow • n.negOnePow • (closedHom g (S.differential x)).1 = _
    rw [smul_smul, Int.units_mul_self, one_smul]
  refine ⟨closedHomOf (M := S) (N := GM (h := h) I (M.shift (-n))) (closedHom g : S →ₗ[Aᵐᵒᵖ] UJ I M) (fun p x hx => ?_) hd, fun x => ?_⟩
  · have hx' : x ∈ (S.shift n).grading (p + -n) := by rw [shift_grading, neg_add_cancel_right]; exact hx
    have h1 : (closedHom g x).1 ∈ M.grading (p + -n) := closedHom_mem g hx'
    show (closedHom g x).1 ∈ (M.shift (-n)).grading p
    rw [shift_grading]; exact h1
  · exact (congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := S) (N := GM (h := h) I (M.shift (-n))) _ _ _) x)).symm

/-- the homotopies on the two sides are the same up to the sign `(-1)^n` -/
theorem tr0 (S M : Mdl h) (n : ℤ) {f f' : Cl S (GM (h := h) I (M.shift (-n)))} {g g' : Cl (S.shift n) (GM I M)} (e : ∀ x : S, (closedHom g x).1 = (closedHom f x).1)
    (e' : ∀ x : S, (closedHom g' x).1 = (closedHom f' x).1) : Hm f = Hm f' ↔ Hm (M := S.shift n) (N := GM I M) g = Hm g' := by
  constructor
  · intro H
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 H
    refine (quotient_map_eq_iff_exists_homotopy _ _).2 ⟨⟨n.negOnePow • (k.1 : S →ₗ[Aᵐᵒᵖ] UJ I M), dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => ?_)⟩, fun x => Subtype.ext ?_⟩
    · rw [shift_grading] at hx
      have h1 : (k.1 x).1 ∈ (M.shift (-n)).grading (p + n + -1) := dgRightModuleCochains.map_mem k hx
      rw [shift_grading, show p + n + -1 + -n = p + -1 by ring] at h1
      show n.negOnePow • (k.1 x).1 ∈ M.grading (p + -1)
      rw [Units.smul_def]; exact zsmul_mem h1 _
    · have h1 : (closedHom f x).1 - (closedHom f' x).1 = (M.shift (-n)).differential (k.1 x).1 + (k.1 (S.differential x)).1 := congrArg Subtype.val (hk x)
      rw [shift_differential_apply, Int.negOnePow_neg] at h1
      have h2 : (S.shift n).differential x = n.negOnePow • S.differential x := shift_differential_apply S n x
      show (closedHom g x).1 - (closedHom g' x).1 = M.differential (n.negOnePow • (show M from (k.1 x).1)) + n.negOnePow • (show M from (k.1 ((S.shift n).differential x)).1)
      have h3 : k.1 (n.negOnePow • S.differential x : S) = n.negOnePow • k.1 (S.differential x) := by
        rw [Units.smul_def, Units.smul_def]; exact map_zsmul k.1 _ _
      rw [e, e', h1, h2, h3]
      show _ = _ + n.negOnePow • n.negOnePow • (show M from (k.1 (S.differential x)).1)
      rw [smul_smul, Int.units_mul_self, one_smul, Units.smul_def, Units.smul_def, map_zsmul]
  · intro H
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 H
    refine (quotient_map_eq_iff_exists_homotopy _ _).2 ⟨⟨n.negOnePow • (k.1 : S →ₗ[Aᵐᵒᵖ] UJ I M), dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => ?_)⟩, fun x => Subtype.ext ?_⟩
    · have hx' : x ∈ (S.shift n).grading (p + -n) := by rw [shift_grading, neg_add_cancel_right]; exact hx
      have h1 : (k.1 x).1 ∈ M.grading (p + -n + -1) := dgRightModuleCochains.map_mem k hx'
      show n.negOnePow • (k.1 x).1 ∈ (M.shift (-n)).grading (p + -1)
      rw [shift_grading, show p + -1 + -n = p + -n + -1 by ring, Units.smul_def]; exact zsmul_mem h1 _
    · have h1 : (closedHom g x).1 - (closedHom g' x).1 = M.differential (k.1 x).1 + (k.1 ((S.shift n).differential x)).1 := congrArg Subtype.val (hk x)
      have h2 : (S.shift n).differential x = n.negOnePow • S.differential x := shift_differential_apply S n x
      have h3 : k.1 (n.negOnePow • S.differential x : S) = n.negOnePow • k.1 (S.differential x : S) := by
        rw [Units.smul_def, Units.smul_def]; exact map_zsmul k.1 _ _
      rw [h2, h3] at h1
      show (closedHom f x).1 - (closedHom f' x).1 = (show M from (M.shift (-n)).differential (n.negOnePow • (show M from (k.1 x).1))) + n.negOnePow • (show M from (k.1 (S.differential x)).1)
      have h4 : (M.shift (-n)).differential (n.negOnePow • (show M from (k.1 x).1)) = M.differential (k.1 x).1 := by
        rw [shift_differential_apply, Int.negOnePow_neg, Units.smul_def n.negOnePow (show M from (k.1 x).1), map_zsmul, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
      rw [← e, ← e', h1]
      exact congrArg₂ (fun a b : M => a + b) h4.symm rfl

end Gen

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem sgn_mem (i : Q) (M : Mdl (gam Q)) (n : ℤ) (y : M) : n.negOnePow • y ∈ UJ (JI i) M ↔ y ∈ UJ (JI i) M := by
  rcases Int.units_eq_one_or n.negOnePow with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, Submodule.neg_mem_iff]

theorem bx_iff (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) : BX i (M.shift (-n)) x ↔ BXn i M n x := by
  have h1 : (M.shift (-n)).grading (-1) = M.grading (-1 - n) := (shift_grading M (-n) (-1)).trans (by rw [sub_eq_add_neg])
  have h2 : (M.shift (-n)).differential x = n.negOnePow • M.differential x := (shift_differential_apply M (-n) x).trans (by rw [Int.negOnePow_neg])
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨h1 ▸ a, b, (sgn_mem i M n _).1 ?_⟩
    rw [h2] at c; exact c
  · rintro ⟨a, b, c⟩
    refine ⟨h1.symm ▸ a, b, ?_⟩
    rw [h2]; exact (sgn_mem i M n _).2 c

theorem isBn_of {i : Q} {M : Mdl (gam Q)} {n : ℤ} {x : M} {b' : Cl (Sm i) (GM (h := gam Q) (JI i) (M.shift (-n)))} (hb' : IsBet i (M.shift (-n)) x b') {b : Cl ((Sm i).shift n) (GM (JI i) M)}
    (e : ∀ s : Sm i, (closedHom b s).1 = (closedHom b' s).1) : IsBn i M n x b := fun w u => by
  have h2 : (M.shift (-n)).differential x = n.negOnePow • M.differential x := (shift_differential_apply M (-n) x).trans (by rw [Int.negOnePow_neg])
  have h1 := hb' w u
  rw [h2] at h1
  refine (e _).trans (h1.trans ?_)
  show op w.1 • x + op u.1 • (n.negOnePow • M.differential x) = op w.1 • x + n.negOnePow • op u.1 • M.differential x
  rw [Units.smul_def, Units.smul_def, smul_comm]

theorem sgn_d (i : Q) (M : Mdl (gam Q)) (n : ℤ) (y : M) : n.negOnePow • M.differential (n.negOnePow • y) = M.differential y := by
  rw [Units.smul_def n.negOnePow y, map_zsmul, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]

theorem inB_iff (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) : (∃ a ∈ UJ (h := gam Q) (JI i) (M.shift (-n)), ∃ y : M.shift (-n), x = a + (M.shift (-n)).differential y) ↔ InB i M x := by
  have h2 : ∀ y : M, (M.shift (-n)).differential y = n.negOnePow • M.differential y := fun y => (shift_differential_apply M (-n) y).trans (by rw [Int.negOnePow_neg])
  constructor
  · rintro ⟨a, ha, y, hy⟩
    refine ⟨a, ha, n.negOnePow • (show M from y), hy.trans ?_⟩
    rw [h2, Units.smul_def, Units.smul_def, map_zsmul]
  · rintro ⟨a, ha, y, hy⟩
    refine ⟨a, ha, n.negOnePow • (show M from y), hy.trans ?_⟩
    exact congrArg (fun t : M => a + t) ((h2 _).trans (sgn_d i M n y)).symm

/-- `BetN` for `M`, from `BASIS` for the shifts of `M` -/
theorem betN_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (M : Mdl (gam Q)) (hM : ∀ n : ℤ, FFP i i (Hof (M.shift (-n)))) : BetN i M := fun n => by
  obtain ⟨h1, h2⟩ := hB i hl (M.shift (-n)) (hM n)
  refine ⟨fun g => ?_, fun x hx => ?_⟩
  · obtain ⟨g0, rfl⟩ := rep (M := (Sm i).shift n) (N := GM (JI i) M) g
    obtain ⟨f, hf⟩ := tr2 (JI i) (Sm i) M n g0
    obtain ⟨x, b', hx, hb', e⟩ := h1 (Hm f)
    obtain ⟨b, hb⟩ := tr1 (JI i) (Sm i) M n b'
    exact ⟨x, b, (bx_iff i M n x).1 hx, isBn_of hb' hb, (tr0 (JI i) (Sm i) M n hb hf).1 e⟩
  · obtain ⟨b', hb', e⟩ := h2 x ((bx_iff i M n x).2 hx)
    obtain ⟨b, hb⟩ := tr1 (JI i) (Sm i) M n b'
    refine ⟨b, isBn_of hb' hb, ?_⟩
    have h3 : Hm (0 : Cl (Sm i) (GM (h := gam Q) (JI i) (M.shift (-n)))) = 0 := (dgClosedToHomotopy ℂ).map_zero _ _
    have h4 : Hm (M := (Sm i).shift n) (N := GM (JI i) M) (0 : Cl ((Sm i).shift n) (GM (JI i) M)) = 0 := (dgClosedToHomotopy ℂ).map_zero _ _
    have h5 := tr0 (JI i) (Sm i) M n (f := b') (f' := 0) (g := b) (g' := 0) hb fun x => by rw [closedHom_zero, closedHom_zero]; rfl
    rw [h3, h4] at h5
    exact h5.symm.trans (e.trans (inB_iff i M n x))

/-- the map `(w, u) ↦ x u` -/
noncomputable def Lx (i : Q) (M : Mdl (gam Q)) (x : M) : (Im i × Pm i) →ₗ[(Gm Q)ᵐᵒᵖ] M where
  toFun s := op s.2.1 • x
  map_add' s t := by
    show op (s.2.1 + t.2.1) • x = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' c s := by
    show op (s.2.1 * c.unop) • x = c • op s.2.1 • x
    rw [MulOpposite.op_mul, op_unop, mul_smul]

/-- the cone of the inclusion `M J → M` -/
noncomputable abbrev Cn (i : Q) (M : Mdl (gam Q)) : Mdl (gam Q) := cone (Gi (JI i) M)

/-- the map `κ_n(x) : S_i[n][1] → Cone(M J → M)`, `s = (w, u) ↦ (β_n(x)(s), -(-1)^n x u)` -/
theorem kap (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) (hx : BXn i M n x) (b : Cl ((Sm i).shift n) (GM (JI i) M)) (hb : IsBn i M n x b) :
    ∃ g : Cl (h := gam Q) (((Sm i).shift n).shift 1) (Cn i M), ∀ s : Im i × Pm i, closedHom g s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M) := by
  let F : (Im i × Pm i) →ₗ[(Gm Q)ᵐᵒᵖ] (GM (JI i) M × M) := LinearMap.prod (closedHom b) (-(n.negOnePow • Lx i M x))
  have hF : ∀ s, F s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M) := fun s => rfl
  have hdeg : ∀ p (s : Im i × Pm i), s ∈ (((Sm i).shift n).shift 1).grading p → F s ∈ (Cn i M).grading p := fun p s hs => by
    rw [shift_grading] at hs
    rw [cone_grading]
    refine ⟨closedHom_mem b hs, ?_⟩
    rw [shift_grading, cone_grading] at hs
    have h1 : op s.2.1 • x ∈ M.grading p := act_mem M (p := p + 1 + n) (q := -1 - n) (by ring) (show s.2.1 ∈ Gr Q (p + 1 + n) from hs.2) hx.1
    show -(n.negOnePow • op s.2.1 • x) ∈ M.grading p
    rw [Units.smul_def]; exact Submodule.neg_mem _ (zsmul_mem h1 _)
  have hd : ∀ s : Im i × Pm i, (Cn i M).differential (F s) = F ((((Sm i).shift n).shift 1).differential s) := fun s => by
    have e1 : (((Sm i).shift n).shift 1).differential s = -((Sm i).shift n).differential s := shift_one_differential_apply ((Sm i).shift n) s
    have e2 : ((Sm i).shift n).differential s = n.negOnePow • (Sm i).differential s := shift_differential_apply (Sm i) n s
    have e3 : F ((((Sm i).shift n).shift 1).differential s) = -F (((Sm i).shift n).differential s) := (congrArg F e1).trans (map_neg F _)
    refine (cone_differential_apply (Gi (JI i) M) (F s)).trans (Eq.trans ?_ e3.symm)
    refine Prod.ext ?_ ?_
    · show -(GM (JI i) M).differential (closedHom b s) = -closedHom b (((Sm i).shift n).differential s)
      rw [differential_closedHom]
    · obtain ⟨w, u⟩ := s
      have e4 : F (((Sm i).shift n).differential ((w, u) : Im i × Pm i)) = n.negOnePow • F ((Sm i).differential ((w, u) : Im i × Pm i)) := (congrArg F e2).trans (by rw [Units.smul_def, Units.smul_def]; exact map_zsmul F _ _)
      have e5 : ((Sm i).differential ((w, u) : Im i × Pm i) : Im i × Pm i).2.1 = w.1 + dG Q u.1 := by
        rw [Sm_d]; exact congrArg (· + dG Q u.1) (incl_apply i w)
      have e6 : (F (((Sm i).shift n).differential ((w, u) : Im i × Pm i))).2 = -(op (w.1 + dG Q u.1) • x) := by
        rw [e4]
        show n.negOnePow • -(n.negOnePow • op ((Sm i).differential ((w, u) : Im i × Pm i) : Im i × Pm i).2.1 • x) = _
        rw [e5, smul_neg, smul_smul, Int.units_mul_self, one_smul]
      show closedHom (Gi (JI i) M) (closedHom b ((w, u) : Im i × Pm i)) + M.differential (-(n.negOnePow • op u.1 • x)) = -(F (((Sm i).shift n).differential ((w, u) : Im i × Pm i))).2
      rw [e6, neg_neg, Gi_apply, hb w u, map_neg, Units.smul_def n.negOnePow (op u.1 • x), map_zsmul, M.isCurvedDGRightModule.leibniz hx.1, ← Units.smul_def, smul_add, smul_smul]
      have e7 : n.negOnePow * (-1 - n : ℤ).negOnePow = -1 := by
        rw [Int.negOnePow_sub, ← mul_assoc, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]; rfl
      rw [e7, Units.neg_smul, one_smul, MulOpposite.op_add, add_smul]; abel
  refine ⟨closedHomOf (M := ((Sm i).shift n).shift 1) (N := Cn i M) F hdeg hd, fun s => ?_⟩
  exact LinearMap.congr_fun (closedHom_closedHomOf (M := ((Sm i).shift n).shift 1) (N := Cn i M) F hdeg hd) s

end Quiver

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

theorem cl_smul {M N : Mdl h} (f : Cl M N) (c : ℂ) (x : M) : closedHom f (c • x) = c • closedHom f x := ((closedHom f).restrictScalars ℂ).map_smul c x

theorem closedHom_sum {J : Type} (s : Finset J) {M N : Mdl h} (f : J → Cl M N) (x : M) : closedHom (∑ p ∈ s, f p) x = ∑ p ∈ s, closedHom (f p) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, closedHom_zero]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, closedHom_add, LinearMap.add_apply, ih]

theorem Hm_sum {J : Type} (s : Finset J) {M N : Mdl h} (f : J → Cl M N) : Hm (∑ p ∈ s, f p) = ∑ p ∈ s, Hm (f p) := (dgClosedToHomotopy ℂ).map_sum f s

/-- `T p` has the cohomology `ℂ [t p]`, `X` is the sum of the `T p` in the homotopy category, and `k : X → C` carries the classes `[t p]` to the basis `[v p]` of the cohomology of `C`. -/
theorem iso_crit {J : Type} [Fintype J] (T : J → Mdl h) (t : ∀ p, T p) (ht : ∀ p, (T p).differential (t p) = 0)
    (hline : ∀ p (z : T p), (T p).differential z = 0 → ∃ (c : ℂ) (y : T p), z = c • t p + (T p).differential y)
    (X C : Mdl h) (hX : KProj h (Hof X)) (hC : KProj h (Hof C)) (ι : ∀ p, Hof (T p) ⟶ Hof X) (π : ∀ p, Hof X ⟶ Hof (T p)) (k : Hof X ⟶ Hof C) (hs : ∑ p, π p ≫ ι p = 𝟙 (Hof X))
    (v : J → C) (hv : ∀ p, ∃ g : Cl (T p) C, Hm g = ι p ≫ k ∧ ∃ y, closedHom g (t p) = v p + C.differential y)
    (span : ∀ z : C, C.differential z = 0 → ∃ (c : J → ℂ) (y : C), z = ∑ p, c p • v p + C.differential y) (ind : ∀ (c : J → ℂ) (y : C), ∑ p, c p • v p = C.differential y → ∀ p, c p = 0) : IsIso k := by
  choose ι' hι using fun p => rep (M := T p) (N := X) (ι p)
  choose π' hπ using fun p => rep (M := X) (N := T p) (π p)
  obtain ⟨k', rfl⟩ := rep (M := X) (N := C) k
  have h1 : ∀ p, ∃ y, closedHom k' (closedHom (ι' p) (t p)) = v p + C.differential y := fun p => by
    obtain ⟨g, hg, y, hy⟩ := hv p
    have e : Hm (ι' p ≫ k') = Hm g := by rw [hg, ← hι]; exact Hm_comp _ _
    obtain ⟨w, hw⟩ := hm_eq e (ht p)
    refine ⟨y + w, ?_⟩
    rw [closedHom_comp, LinearMap.comp_apply] at hw
    rw [hw, hy, map_add, add_assoc]
  choose w hw using h1
  have h2 : ∀ z : X, X.differential z = 0 → ∃ (c : J → ℂ) (y : X), z = ∑ p, c p • closedHom (ι' p) (t p) + X.differential y := fun z hz => by
    have e : Hm (𝟙 _ : Cl X X) = Hm (∑ p, π' p ≫ ι' p) := by
      rw [Hm_sum]
      refine (Hm_id X).trans (hs.symm.trans (Finset.sum_congr rfl fun p _ => ?_))
      rw [← hι, ← hπ]; exact (Hm_comp _ _).symm
    obtain ⟨y0, hy0⟩ := hm_eq e hz
    have h3 : ∀ p, ∃ (c : ℂ) (y : T p), closedHom (π' p) z = c • t p + (T p).differential y := fun p => hline p _ (by rw [differential_closedHom, hz, map_zero])
    choose c y hy using h3
    refine ⟨c, ∑ p, closedHom (ι' p) (y p) + y0, ?_⟩
    have h4 : z = closedHom (∑ p, π' p ≫ ι' p) z + X.differential y0 := (LinearMap.congr_fun (closedHom_id X) z).symm.trans hy0
    refine h4.trans ?_
    rw [closedHom_sum, map_add, map_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [closedHom_comp, LinearMap.comp_apply, hy, map_add, cl_smul, differential_closedHom]
  have h5 : ∀ c : J → ℂ, closedHom k' (∑ p, c p • closedHom (ι' p) (t p)) = ∑ p, c p • v p + C.differential (∑ p, c p • w p) := fun c => by
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cl_smul, hw, smul_add, map_smul]
  refine iso_of_cone k' hX hC (acyclic_cone k' (fun s hs' => ?_) fun z hz u hu => ?_)
  · obtain ⟨c, y, hy⟩ := span s hs'
    refine ⟨∑ p, c p • closedHom (ι' p) (t p), ?_, y - ∑ p, c p • w p, ?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [map_smul, differential_closedHom, ht, map_zero, smul_zero]
    · rw [h5, hy, map_sub]; abel
  · obtain ⟨c, y, hy⟩ := h2 z hz
    have h6 : ∑ p, c p • v p = C.differential (u - closedHom k' y - ∑ p, c p • w p) := by
      rw [map_sub, map_sub, ← hu, hy, map_add, h5, differential_closedHom]; abel
    refine ⟨y, ?_⟩
    have h7 : ∑ p, c p • closedHom (ι' p) (t p) = 0 := Finset.sum_eq_zero fun p _ => by rw [ind c _ h6 p, zero_smul]
    rw [hy, h7, zero_add]

end Gen

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section Asm

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `E → F → C' → E[1]` be distinguished, `b p : Y p → E`, and `κ p : Y p[1] → C'` with `κ p ≫ r = -(b p)[1]`, such that the `κ p` give an isomorphism from `X[1]`, `X` the sum of the `Y p`.
Then `X → E → F` is a part of a distinguished triangle. -/
theorem asm {J : Type} [Fintype J] (Y : J → C) {E F C' : C} (η : E ⟶ F) (q : F ⟶ C') (r : C' ⟶ E⟦(1 : ℤ)⟧) (hT : Triangle.mk η q r ∈ distTriang C) (b : ∀ p, Y p ⟶ E)
    (κ : ∀ p, (Y p)⟦(1 : ℤ)⟧ ⟶ C') (h1 : ∀ p, κ p ≫ r = -(b p)⟦(1 : ℤ)⟧')
    (h2 : ∀ (X : C) (ι : ∀ p, Y p ⟶ X) (π : ∀ p, X ⟶ Y p) (k : X⟦(1 : ℤ)⟧ ⟶ C'), ∑ p, π p ≫ ι p = 𝟙 X → (∀ p, (ι p)⟦(1 : ℤ)⟧' ≫ k = κ p) → IsIso k) :
    ∃ (X : C) (ι : ∀ p, Y p ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧), Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p) ∧ Triangle.mk ev η δ ∈ distTriang C := by
  classical
  have hs : ∑ p, biproduct.π Y p ≫ biproduct.ι Y p = 𝟙 (⨁ Y) := biproduct.total
  have hs1 : ∑ p, (biproduct.π Y p)⟦(1 : ℤ)⟧' ≫ (biproduct.ι Y p)⟦(1 : ℤ)⟧' = 𝟙 ((⨁ Y)⟦(1 : ℤ)⟧) := by
    rw [← (shiftFunctor C (1 : ℤ)).map_id, ← hs, Functor.map_sum]
    exact Finset.sum_congr rfl fun p _ => ((shiftFunctor C (1 : ℤ)).map_comp _ _).symm
  obtain ⟨k, hk⟩ : ∃ k : (⨁ Y)⟦(1 : ℤ)⟧ ⟶ C', ∀ p, (biproduct.ι Y p)⟦(1 : ℤ)⟧' ≫ k = κ p := by
    refine ⟨∑ p, (biproduct.π Y p)⟦(1 : ℤ)⟧' ≫ κ p, fun p => ?_⟩
    rw [Preadditive.comp_sum, Finset.sum_eq_single p]
    · rw [← Category.assoc, ← Functor.map_comp, biproduct.ι_π_self, (shiftFunctor C (1 : ℤ)).map_id, Category.id_comp]
    · intro p' _ hp
      rw [← Category.assoc, ← Functor.map_comp, biproduct.ι_π_ne _ hp.symm, Functor.map_zero, zero_comp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  obtain ⟨e, rfl⟩ : ∃ e : (⨁ Y)⟦(1 : ℤ)⟧ ≅ C', e.hom = k := ⟨@asIso _ _ _ _ k (h2 _ _ _ k hs hk), rfl⟩
  have hev : -((biproduct.desc b)⟦(1 : ℤ)⟧') = e.hom ≫ r := by
    rw [← Category.id_comp (-((biproduct.desc b)⟦(1 : ℤ)⟧')), ← Category.id_comp (e.hom ≫ r), ← hs1, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Category.assoc, Category.assoc, Preadditive.comp_neg, ← Functor.map_comp, biproduct.ι_desc, ← Category.assoc _ e.hom r, hk, h1]
  refine ⟨⨁ Y, biproduct.ι Y, biproduct.desc b, q ≫ e.inv, ⟨biproduct.isColimit Y⟩, fun p => biproduct.ι_desc _ _, ?_⟩
  rw [rotate_distinguished_triangle]
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_)
  · show η ≫ 𝟙 _ = 𝟙 _ ≫ η
    rw [Category.comp_id, Category.id_comp]
  · show (q ≫ e.inv) ≫ e.hom = 𝟙 _ ≫ q
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]
  · show (-((biproduct.desc b)⟦(1 : ℤ)⟧')) ≫ (𝟙 E)⟦(1 : ℤ)⟧' = e.hom ≫ r
    rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id, hev]

end Asm

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the sign `(-1)^n` as a complex number -/
def sgT (n : ℤ) : ℂ := ((n.negOnePow : ℤˣ) : ℤ)

theorem sgT_smul {M : Type} [AddCommGroup M] [Module ℂ M] (n : ℤ) (m : M) : n.negOnePow • m = sgT n • m := by
  rw [Units.smul_def, sgT, Int.cast_smul_eq_zsmul]

theorem sgT_sq (n : ℤ) : sgT n * sgT n = 1 := by
  unfold sgT; rw [← Int.cast_mul, sgn_sq, Int.cast_one]

noncomputable abbrev S1 (i : Q) (n : ℤ) : Mdl (gam Q) := ((Sm i).shift n).shift 1

theorem S1_cyc (i : Q) (n : ℤ) : (S1 i n).differential (x0 i) = 0 := by
  have e1 : (S1 i n).differential (x0 i) = -((Sm i).shift n).differential (x0 i) := shift_one_differential_apply ((Sm i).shift n) (x0 i)
  have e2 : ((Sm i).shift n).differential (x0 i) = n.negOnePow • (Sm i).differential (x0 i) := shift_differential_apply (Sm i) n (x0 i)
  rw [e1, e2, x0_cyc, smul_zero]; exact neg_zero

theorem S1_line (i : Q) (n : ℤ) (z : S1 i n) (hz : (S1 i n).differential z = 0) : ∃ (c : ℂ) (y : S1 i n), z = c • (show S1 i n from x0 i) + (S1 i n).differential y := by
  obtain ⟨c, y, hy⟩ := Sm_line i (cyc_shift (h := gam Q) (Sm i) n z (cyc_shift (h := gam Q) ((Sm i).shift n) 1 z hz))
  obtain ⟨y1, h1⟩ := bnd_shift (h := gam Q) (Sm i) n y
  obtain ⟨y2, h2⟩ := bnd_shift (h := gam Q) ((Sm i).shift n) 1 y1
  exact ⟨c, y2, hy.trans (congrArg (fun t : Sm i => c • x0 i + t) (h2.trans h1).symm)⟩

/-- the second projection of the cone -/
def sndC (i : Q) (M : Mdl (gam Q)) : Cn i M →ₗ[ℂ] M where
  toFun z := (show GM (JI i) M × M from z).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sndC_d (i : Q) (M : Mdl (gam Q)) (z : GM (JI i) M × M) : sndC i M ((Cn i M).differential z) = z.1.1 + M.differential z.2 := by
  rw [show (Cn i M).differential z = _ from cone_differential_apply (Gi (JI i) M) z]
  exact congrArg (· + M.differential z.2) (Gi_apply (JI i) M z.1)

/-- a cocycle of the cone is given by its second component -/
theorem coc_ext (i : Q) (M : Mdl (gam Q)) {z z' : Cn i M} (hz : (Cn i M).differential z = 0) (hz' : (Cn i M).differential z' = 0) (e : sndC i M z = sndC i M z') : z = z' := by
  have h1 := (sndC_d i M z).symm.trans (congrArg (sndC i M) hz)
  have h2 := (sndC_d i M z').symm.trans (congrArg (sndC i M) hz')
  have e' : (show GM (JI i) M × M from z).2 = (show GM (JI i) M × M from z').2 := e
  refine Prod.ext (Subtype.ext ?_) e'
  rw [e'] at h1
  exact add_right_cancel (h1.trans h2.symm)

/-- the value of `κ_n(x)` on the generator has the second component `-(-1)^n x` -/
theorem kap_x0 {i : Q} {M : Mdl (gam Q)} {n : ℤ} {x : M} (hx : BXn i M n x) {b : Cl ((Sm i).shift n) (GM (JI i) M)} {g : Cl (h := gam Q) (S1 i n) (Cn i M)}
    (hg : ∀ s : Im i × Pm i, closedHom g s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M)) : sndC i M (closedHom g (x0 i)) = -(sgT n • x) := by
  have h1 := congrArg (sndC i M) (hg ((0, ⟨ei i, ei_mul i⟩) : Im i × Pm i))
  refine h1.trans ?_
  show -(n.negOnePow • op (ei i) • x) = _
  rw [hx.2.1, sgT_smul]

/-- the classes of the `κ(x p)` on the generators are a basis of the cohomology of the cone, so the sum of the maps `κ(x p)` is an isomorphism -/
theorem ho_iso (i : Q) (M : Mdl (gam Q)) (hC : KProj (gam Q) (Hof (Cn i M))) {J : Type} [Fintype J] (n : J → ℤ) (x : J → M) (hx : ∀ p, BXn i M (n p) (x p))
    (span : ∀ m : M, M.differential m ∈ UJ (JI i) M → ∃ c : J → ℂ, InB i M (m - ∑ p, c p • x p)) (ind : ∀ c : J → ℂ, InB i M (∑ p, c p • x p) → ∀ p, c p = 0)
    (K : ∀ p, Cl (h := gam Q) (S1 i (n p)) (Cn i M)) (hK : ∀ p, sndC i M (closedHom (K p) (x0 i)) = -(sgT (n p) • x p))
    (X : Mdl (gam Q)) (hX : KProj (gam Q) (Hof X)) (ι : ∀ p, Hof (S1 i (n p)) ⟶ Hof X) (π : ∀ p, Hof X ⟶ Hof (S1 i (n p))) (k : Hof X ⟶ Hof (Cn i M))
    (hs : ∑ p, π p ≫ ι p = 𝟙 (Hof X)) (hk : ∀ p, ι p ≫ k = Hm (K p)) : IsIso k := by
  have hv : ∀ p, (Cn i M).differential (closedHom (K p) (x0 i)) = 0 := fun p => by
    rw [differential_closedHom]; exact (congrArg (closedHom (K p)) (S1_cyc i (n p))).trans (map_zero _)
  have hsum : ∀ c : J → ℂ, sndC i M (∑ p, c p • closedHom (K p) (x0 i)) = ∑ p, (-(c p * sgT (n p))) • x p := fun c => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, hK, smul_neg, smul_smul, neg_smul]
  refine iso_crit (fun p => S1 i (n p)) (fun p => x0 i) (fun p => S1_cyc i (n p)) (fun p => S1_line i (n p)) X (Cn i M) hX hC ι π k hs (fun p => closedHom (K p) (x0 i))
    (fun p => ⟨K p, (hk p).symm, 0, by rw [map_zero, add_zero]⟩) (fun z hz => ?_) fun c y hy p => ?_
  · have h1 := (sndC_d i M z).symm.trans (congrArg (sndC i M) hz)
    have h2 : M.differential (sndC i M z) ∈ UJ (JI i) M := by
      have h3 : M.differential (sndC i M z) = -(show GM (JI i) M × M from z).1.1 := eq_neg_of_add_eq_zero_right (h1.trans (map_zero _))
      rw [h3]; exact Submodule.neg_mem _ (show GM (JI i) M × M from z).1.2
    obtain ⟨c, a, ha, y, e⟩ := span _ h2
    refine ⟨fun p => -(c p * sgT (n p)), ((⟨a, ha⟩, y) : GM (JI i) M × M), coc_ext i M hz ?_ ?_⟩
    · rw [map_add, sq0, add_zero, map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [map_smul, hv, smul_zero]
    · rw [map_add, hsum, sndC_d]
      have h4 : ∑ p, (-(-(c p * sgT (n p)) * sgT (n p))) • x p = ∑ p, c p • x p := Finset.sum_congr rfl fun p _ => by
        rw [neg_mul, neg_neg, mul_assoc, sgT_sq, mul_one]
      rw [h4]
      show sndC i M z = _ + (a + M.differential y)
      rw [← e]; abel
  · have h1 := congrArg (sndC i M) hy
    rw [hsum, sndC_d] at h1
    have h2 := ind _ ⟨_, (show GM (JI i) M × M from y).1.2, _, h1⟩ p
    have h3 : c p * sgT (n p) = 0 := neg_eq_zero.1 h2
    rw [← mul_one (c p), ← sgT_sq (n p), ← mul_assoc, h3, zero_mul]

end Quiver

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section Lift

universe v u v' u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {H : Type u'} [Category.{v'} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H] [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] [Linear ℂ H]

/-- `V : C → H` is a fully faithful triangulated functor, `N → V F → Z → N[1]` is distinguished in `H`, `E → F` is `u` followed by `N → V F`; `B n` is a basis of `Hom(V S[n], N)`, and the maps
`K p : V S[n][1] → Z` over the vectors of the bases are lifts of the `-(B p)[1]` that give an isomorphism from the sum. Then the last clause of `IsTwist` holds for `E → F`. -/
theorem lift_clause (V : C ⥤ H) [V.Full] [V.Faithful] [V.Additive] [V.Linear ℂ] [V.CommShift ℤ] [V.IsTriangulated] (S E F : C) (η : E ⟶ F) {N Z : H} (u : V.obj E ≅ N) (inc : N ⟶ V.obj F) (q0 : V.obj F ⟶ Z)
    (r0 : Z ⟶ N⟦(1 : ℤ)⟧) (hT0 : Triangle.mk inc q0 r0 ∈ distTriang H) (hη : V.map η = u.hom ≫ inc) (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ ((V.obj S)⟦n⟧ ⟶ N)) (hd : {n | d n ≠ 0}.Finite)
    (K : ∀ p : (Σ n : ℤ, Fin (d n)), ((V.obj S)⟦p.1⟧)⟦(1 : ℤ)⟧ ⟶ Z) (hK : ∀ p, K p ≫ r0 = -(B p.1 p.2)⟦(1 : ℤ)⟧')
    (hiso : ∀ [Fintype (Σ n : ℤ, Fin (d n))] (X : C) (ι : ∀ p : (Σ n : ℤ, Fin (d n)), ((V.obj S)⟦p.1⟧)⟦(1 : ℤ)⟧ ⟶ V.obj X) (π : ∀ p : (Σ n : ℤ, Fin (d n)), V.obj X ⟶ ((V.obj S)⟦p.1⟧)⟦(1 : ℤ)⟧) (k : V.obj X ⟶ Z),
      ∑ p, π p ≫ ι p = 𝟙 _ → (∀ p, ι p ≫ k = K p) → IsIso k) :
    ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η δ ∈ distTriang C := by
  classical
  have hJ : Finite (Σ n : ℤ, Fin (d n)) := by
    have := hd.to_subtype
    refine Finite.of_injective (β := Σ n : {n | d n ≠ 0}, Fin (d n.1)) (fun p => ⟨⟨p.1, fun h => (Fin.cast h p.2).elim0⟩, p.2⟩) ?_
    rintro ⟨n, k⟩ ⟨n', k'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : n = n' := congrArg Subtype.val h1
    obtain rfl : k = k' := eq_of_heq h2
    rfl
  let _ : Fintype (Σ n : ℤ, Fin (d n)) := Fintype.ofFinite _
  let a : ∀ n : ℤ, V.obj (S⟦n⟧) ≅ (V.obj S)⟦n⟧ := fun n => (V.commShiftIso n).app S
  let a1 : ∀ n : ℤ, V.obj ((S⟦n⟧)⟦(1 : ℤ)⟧) ≅ ((V.obj S)⟦n⟧)⟦(1 : ℤ)⟧ := fun n => (V.commShiftIso (1 : ℤ)).app (S⟦n⟧) ≪≫ (shiftFunctor H (1 : ℤ)).mapIso (a n)
  let L : ∀ n : ℤ, ((V.obj S)⟦n⟧ ⟶ N) ≃ₗ[ℂ] (S⟦n⟧ ⟶ E) := fun n =>
    { toFun := fun g => V.preimage ((a n).hom ≫ g ≫ u.inv)
      invFun := fun f => (a n).inv ≫ V.map f ≫ u.hom
      map_add' := fun g g' => V.map_injective (by rw [V.map_add, V.map_preimage, V.map_preimage, V.map_preimage, Preadditive.add_comp, Preadditive.comp_add])
      map_smul' := fun c g => V.map_injective (by rw [RingHom.id_apply, V.map_smul, V.map_preimage, V.map_preimage, Linear.smul_comp, Linear.comp_smul])
      left_inv := fun g => by simp only [V.map_preimage, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      right_inv := fun f => V.map_injective (by simp only [V.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]) }
  have hL : ∀ n g, V.map (L n g) = (a n).hom ≫ g ≫ u.inv := fun n g => V.map_preimage _
  obtain ⟨Z', q, r, hT⟩ := distinguished_cocone_triangle η
  have hT1 := V.map_distinguished _ hT
  have hsq : V.map η ≫ 𝟙 (V.obj F) = u.hom ≫ inc := by rw [Category.comp_id, hη]
  let e := isoTriangleOfIso₁₂ (V.mapTriangle.obj (Triangle.mk η q r)) (Triangle.mk inc q0 r0) hT1 hT0 u (Iso.refl _) hsq
  let c : V.obj Z' ≅ Z := Triangle.π₃.mapIso e
  have hc : (V.map r ≫ (V.commShiftIso (1 : ℤ)).hom.app E) ≫ u.hom⟦(1 : ℤ)⟧' = c.hom ≫ r0 := by
    have h1 := e.hom.comm₃
    have h2 : e.hom.hom₁ = u.hom := isoTriangleOfIso₁₂_hom_hom₁ _ _ _ _ _ _ _
    rw [h2] at h1
    exact h1
  refine ⟨d, fun n => (B n).map (L n), ?_⟩
  refine Exists.elim (asm (fun p : (Σ n : ℤ, Fin (d n)) => S⟦p.1⟧) η q r hT (fun p => L p.1 (B p.1 p.2)) (fun p => V.preimage ((a1 p.1).hom ≫ K p ≫ c.inv)) (fun p => ?_)
    (fun X ι π k hs hk => ?_)) ?_
  rotate_left 2
  · rintro X ⟨ι, ev, δ, h1, h2, h3⟩
    exact ⟨X, ι, ev, δ, hd, h1, fun p => (h2 p).trans ((B p.1).map_apply _ _).symm, h3⟩
  ·
    refine V.map_injective ?_
    rw [← cancel_mono ((V.commShiftIso (1 : ℤ)).hom.app E), ← cancel_mono (u.hom⟦(1 : ℤ)⟧')]
    have e1 : (V.map (V.preimage ((a1 p.1).hom ≫ K p ≫ c.inv) ≫ r) ≫ (V.commShiftIso (1 : ℤ)).hom.app E) ≫ u.hom⟦(1 : ℤ)⟧' = -((a1 p.1).hom ≫ (B p.1 p.2)⟦(1 : ℤ)⟧') := by
      rw [V.map_comp, V.map_preimage, Category.assoc, Category.assoc, ← Category.assoc (V.map r), hc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hK, Preadditive.comp_neg]
    have e2 : (V.map (-(L p.1 (B p.1 p.2))⟦(1 : ℤ)⟧') ≫ (V.commShiftIso (1 : ℤ)).hom.app E) ≫ u.hom⟦(1 : ℤ)⟧' = -((a1 p.1).hom ≫ (B p.1 p.2)⟦(1 : ℤ)⟧') := by
      have e3 : V.map ((L p.1 (B p.1 p.2))⟦(1 : ℤ)⟧') ≫ (V.commShiftIso (1 : ℤ)).hom.app E = (V.commShiftIso (1 : ℤ)).hom.app (S⟦p.1⟧) ≫ (V.map (L p.1 (B p.1 p.2)))⟦(1 : ℤ)⟧' :=
        V.commShiftIso_hom_naturality (L p.1 (B p.1 p.2)) (1 : ℤ)
      rw [V.map_neg, Preadditive.neg_comp, Preadditive.neg_comp, e3, hL, Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
      simp only [a1, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    exact e1.trans e2.symm
  ·
    have h4 : IsIso (V.map k ≫ c.hom) := by
      refine hiso (X⟦(1 : ℤ)⟧) (fun p => (a1 p.1).inv ≫ V.map ((ι p)⟦(1 : ℤ)⟧')) (fun p => V.map ((π p)⟦(1 : ℤ)⟧') ≫ (a1 p.1).hom) (V.map k ≫ c.hom) ?_ fun p => ?_
      · have h5 : ∀ p, (V.map ((π p)⟦(1 : ℤ)⟧') ≫ (a1 p.1).hom) ≫ (a1 p.1).inv ≫ V.map ((ι p)⟦(1 : ℤ)⟧') = V.map ((π p ≫ ι p)⟦(1 : ℤ)⟧') := fun p => by
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← V.map_comp, ← Functor.map_comp]
        rw [Finset.sum_congr rfl fun p _ => h5 p, ← V.map_sum, ← (shiftFunctor C (1 : ℤ)).map_sum, hs, (shiftFunctor C (1 : ℤ)).map_id, V.map_id]
      · rw [Category.assoc, ← Category.assoc (V.map _), ← V.map_comp, hk, V.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    have h6 : IsIso (V.map k) := IsIso.of_isIso_comp_right (V.map k) c.hom
    exact isIso_of_reflects_iso k V

end Lift

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

/-- the third map of the cone triangle: minus the projection -/
noncomputable def cpr {M N : Mdl h} (f : Cl M N) : Hof (cone f) ⟶ (Hof M)⟦(1 : ℤ)⟧ := -(Hm (M := cone f) (N := M.shift 1) (coneProjection f))

theorem cone_dist {M N : Mdl h} (f : Cl M N) : Triangle.mk (Hm f) (Hm (coneInclusion f)) (cpr f) ∈ distTriang (Ho h) := coneTriangle_distinguished f

theorem comp_cpr {M N P : Mdl h} (f : Cl M N) (g : Hof P ⟶ Hof (cone f)) : g ≫ cpr f = -(g ≫ Hm (M := cone f) (N := M.shift 1) (coneProjection f)) := Preadditive.comp_neg _ _

/-- the naturality of `E ≅ G Φ E → Φ E` for a natural isomorphism `u` -/
noncomputable def etaOf {D : Type*} [Category D] {H : Type*} [Category H] (V : D ⥤ H) [V.Full] [V.Faithful] (G : H ⥤ H) (g : G ⟶ 𝟭 H) (Φ : D ⥤ D) (u : Φ ⋙ V ⋙ G ≅ V) : 𝟭 D ⟶ Φ where
  app E := V.preimage (u.inv.app E ≫ g.app (V.obj (Φ.obj E)))
  naturality E F f := V.map_injective (by
    have e1 : V.map f ≫ u.inv.app F = u.inv.app E ≫ G.map (V.map (Φ.map f)) := u.inv.naturality f
    have e2 : G.map (V.map (Φ.map f)) ≫ g.app (V.obj (Φ.obj F)) = g.app (V.obj (Φ.obj E)) ≫ V.map (Φ.map f) := g.naturality (V.map (Φ.map f))
    rw [V.map_comp, V.map_comp, V.map_preimage, V.map_preimage, Functor.id_map, ← Category.assoc, e1, Category.assoc, e2, Category.assoc])

theorem etaOf_map {D : Type*} [Category D] {H : Type*} [Category H] (V : D ⥤ H) [V.Full] [V.Faithful] (G : H ⥤ H) (g : G ⟶ 𝟭 H) (Φ : D ⥤ D) (u : Φ ⋙ V ⋙ G ≅ V) (E : D) :
    V.map ((etaOf V G g Φ u).app E) = u.inv.app E ≫ g.app (V.obj (Φ.obj E)) := V.map_preimage _

/-- the component at `E` -/
def isoOf {D : Type*} [Category D] {H : Type*} [Category H] (V : D ⥤ H) (G : H ⥤ H) (Φ : D ⥤ D) (u : Φ ⋙ V ⋙ G ≅ V) (E : D) : V.obj E ≅ G.obj (V.obj (Φ.obj E)) :=
  ⟨u.inv.app E, u.hom.app E, u.inv_hom_id_app E, u.hom_inv_id_app E⟩

end Gen

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- `κ` followed by the projection of the cone is `β[1]` -/
theorem kap_proj {i : Q} {M : Mdl (gam Q)} {n : ℤ} {x : M} {b : Cl ((Sm i).shift n) (GM (JI i) M)} {g : Cl (h := gam Q) (S1 i n) (Cn i M)}
    (hg : ∀ s : Im i × Pm i, closedHom g s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M)) :
    Hm (M := S1 i n) (N := Cn i M) g ≫ Hm (M := Cn i M) (N := (GM (JI i) M).shift 1) (coneProjection (Gi (JI i) M)) = (shiftFunctor (Ho (gam Q)) (1 : ℤ)).map (Hm (M := (Sm i).shift n) (N := GM (JI i) M) b) := by
  have h1 : (shiftFunctor (Ho (gam Q)) (1 : ℤ)).map (Hm (M := (Sm i).shift n) (N := GM (JI i) M) b) = Hm (M := S1 i n) (N := (GM (JI i) M).shift 1) ((closedShiftFunctor 1).map b) := homotopyShiftFunctor_map_quotient 1 b
  refine ((Hm_comp _ _).symm.trans (congrArg Hm (closedHom_ext fun s => ?_))).trans h1.symm
  have h2 := LinearMap.congr_fun (closedHom_comp g (coneProjection (Gi (JI i) M))) s
  have h3 := LinearMap.congr_fun (closedHom_closedShiftFunctor_map 1 b) s
  refine h2.trans (Eq.trans ?_ h3.symm)
  rw [LinearMap.comp_apply, closedHom_coneProjection]
  exact congrArg (fun t : GM (JI i) M × M => t.1) (hg s)

/-- the data of the triangle in the homotopy category: the bases, the maps into the cone, and the isomorphism from their sum -/
theorem ho_data (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (M : Mdl (gam Q)) (hf : FinCoh (gam Q) (Hof M)) (hk : KProj (gam Q) (Hof M)) (gf : FinCoh (gam Q) (Hof (GM (JI i) M)))
    (gk : KProj (gam Q) (Hof (GM (JI i) M))) :
    ∃ (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M))) (K : ∀ p : (Σ n : ℤ, Fin (d n)), Hof (S1 i p.1) ⟶ Hof (Cn i M)), {n | d n ≠ 0}.Finite ∧
      (∀ p, K p ≫ cpr (Gi (JI i) M) = -(shiftFunctor (Ho (gam Q)) (1 : ℤ)).map (B p.1 p.2)) ∧
      ∀ [Fintype (Σ n : ℤ, Fin (d n))] (X : Mdl (gam Q)) (_ : KProj (gam Q) (Hof X)) (ι : ∀ p : (Σ n : ℤ, Fin (d n)), Hof (S1 i p.1) ⟶ Hof X) (π : ∀ p : (Σ n : ℤ, Fin (d n)), Hof X ⟶ Hof (S1 i p.1)) (k : Hof X ⟶ Hof (Cn i M)),
        ∑ p, π p ≫ ι p = 𝟙 _ → (∀ p, ι p ≫ k = K p) → IsIso k := by
  have hbet : BetN i M := betN_of i hl hB M fun n => hP ⟨Hof (M.shift (-n)), fin_shift hf (-n), kproj_shift hk (-n)⟩
  obtain ⟨d, B, x, hd, hx, hsi⟩ := hF i M hbet (cone_fin (Gi (JI i) M) gf hf)
  have hC : KProj (gam Q) (Hof (Cn i M)) := kproj_cone (Gi (JI i) M) gk hk
  choose hbx bc hbc hbB using hx
  choose K hK using fun p : (Σ n : ℤ, Fin (d n)) => kap i M p.1 (x p.1 p.2) (hbx p.1 p.2) (bc p.1 p.2) (hbc p.1 p.2)
  refine ⟨d, B, fun p => Hm (M := S1 i p.1) (N := Cn i M) (K p), hd, fun p => ?_, ?_⟩
  · have e1 := kap_proj (hK p)
    rw [hbB] at e1
    exact (comp_cpr (Gi (JI i) M) (P := S1 i p.1) (Hm (M := S1 i p.1) (N := Cn i M) (K p))).trans (congrArg Neg.neg e1)
  · intro _ X hX ι π k hs hk'
    exact ho_iso i M hC (fun p : (Σ n : ℤ, Fin (d n)) => p.1) (fun p => x p.1 p.2) (fun p => hbx p.1 p.2) hsi.1 hsi.2 K (fun p => kap_x0 (hbx p.1 p.2) (hK p)) X hX ι π k hs hk'

end Quiver

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section Lift

universe v u v' u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {H : Type u'} [Category.{v'} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H] [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] [Linear ℂ H]

/-- a triangle `N → Y → Z → N[1]`, a finite family of bases of the `Hom(S[n], N)`, and maps `K p : S[n][1] → Z` that lift the `-(B p)[1]` and give an isomorphism from the sum -/
def HoClause (P : ObjectProperty H) (S Y N : H) (inc : N ⟶ Y) : Prop :=
  ∃ (Z : H) (q0 : Y ⟶ Z) (r0 : Z ⟶ N⟦(1 : ℤ)⟧) (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ N)) (K : ∀ p : (Σ n : ℤ, Fin (d n)), (S⟦p.1⟧)⟦(1 : ℤ)⟧ ⟶ Z),
    Triangle.mk inc q0 r0 ∈ distTriang H ∧ {n | d n ≠ 0}.Finite ∧ (∀ p, K p ≫ r0 = -(B p.1 p.2)⟦(1 : ℤ)⟧') ∧
      ∀ [Fintype (Σ n : ℤ, Fin (d n))] (X : H) (_ : P X) (ι : ∀ p : (Σ n : ℤ, Fin (d n)), (S⟦p.1⟧)⟦(1 : ℤ)⟧ ⟶ X) (π : ∀ p : (Σ n : ℤ, Fin (d n)), X ⟶ (S⟦p.1⟧)⟦(1 : ℤ)⟧) (k : X ⟶ Z),
        ∑ p, π p ≫ ι p = 𝟙 _ → (∀ p, ι p ≫ k = K p) → IsIso k

theorem lift_clause2 (V : C ⥤ H) [V.Full] [V.Faithful] [V.Additive] [V.Linear ℂ] [V.CommShift ℤ] [V.IsTriangulated] (P : ObjectProperty H) (hP : ∀ X : C, P (V.obj X)) (S E F : C) (η : E ⟶ F) {S' Y N : H}
    (hS : V.obj S = S') (u : V.obj E ≅ N) (inc : N ⟶ Y) (hY : V.obj F = Y) (hη : V.map η ≫ eqToHom hY = u.hom ≫ inc) (h : HoClause P S' Y N inc) :
    ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η δ ∈ distTriang C := by
  subst hS hY
  rw [eqToHom_refl, Category.comp_id] at hη
  obtain ⟨Z, q0, r0, d, B, K, hT, hd, hK, hi⟩ := h
  exact lift_clause V S E F η u inc q0 r0 hT hη d B hd K hK fun X ι π k => hi (V.obj X) (hP X) ι π k

end Lift

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG SIMPLES

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {δ : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 δ}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

theorem hoClause_of (S N M : Mdl h) (f : Cl N M) (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (Hof (S.shift n) ⟶ Hof N)) (K : ∀ p : (Σ n : ℤ, Fin (d n)), Hof ((S.shift p.1).shift 1) ⟶ Hof (cone f)) (hd : {n | d n ≠ 0}.Finite)
    (hK : ∀ p, K p ≫ cpr f = -(shiftFunctor (Ho h) (1 : ℤ)).map (B p.1 p.2))
    (hi : ∀ [Fintype (Σ n : ℤ, Fin (d n))] (X : Mdl h) (_ : KProj h (Hof X)) (ι : ∀ p : (Σ n : ℤ, Fin (d n)), Hof ((S.shift p.1).shift 1) ⟶ Hof X) (π : ∀ p : (Σ n : ℤ, Fin (d n)), Hof X ⟶ Hof ((S.shift p.1).shift 1)) (k : Hof X ⟶ Hof (cone f)),
        ∑ p, π p ≫ ι p = 𝟙 _ → (∀ p, ι p ≫ k = K p) → IsIso k) : HoClause (KProj h) (Hof S) (Hof M) (Hof N) (Hm f) := by
  refine ⟨Hof (cone f), Hm (coneInclusion f), cpr f, d, B, K, cone_dist f, hd, hK, ?_⟩
  intro _ X hX ι π k h1 h2
  exact hi X.obj hX ι π k h1 h2

end Gen

end TWIST

end

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the data of the triangle in the homotopy category, as one statement -/
theorem ho_clause (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (M : Mdl (gam Q)) (hf : FinCoh (gam Q) (Hof M)) (hk : KProj (gam Q) (Hof M)) (gf : FinCoh (gam Q) (Hof (GM (JI i) M)))
    (gk : KProj (gam Q) (Hof (GM (JI i) M))) : HoClause (KProj (gam Q)) (Hof (Sm i)) (Hof M) (Hof (GM (JI i) M)) (Hm (Gi (JI i) M)) := by
  obtain ⟨d, B, K, hd, hK, hi⟩ := ho_data i hl hB hP hF M hf hk gf gk
  exact hoClause_of (h := gam Q) (Sm i) (GM (JI i) M) M (Gi (JI i) M) d B K hd hK hi

/-- the last clause of `IsTwist` for one map `E → F` that is `E ≅ F J → F` -/
theorem clause_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (E F : DQ Q) (u : E.obj ≅ (GI i).obj F.obj) (η : E ⟶ F) (hη : (inD Q).map η = u.hom ≫ (Gη (gam Q) (JI i)).app F.obj) :
    ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ ((So Q i)⟦n⟧ ⟶ E)) (X : DQ Q) (ι : ∀ p : Σ n : ℤ, Fin (d n), (So Q i)⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η δ ∈ distTriang (DQ Q) := by
  have hG : (FinCoh (gam Q) ⊓ KProj (gam Q)) (Hof (GM (JI i) F.obj.obj)) := (FinCoh (gam Q) ⊓ KProj (gam Q)).prop_of_iso u E.property
  have h := ho_clause i hl hB hP hF F.obj.obj F.property.1 F.property.2 hG.1 hG.2
  refine lift_clause2 (inD Q) (KProj (gam Q)) (fun X => X.property.2) (So Q i) E F η (S' := Hof (Sm i)) (Y := Hof F.obj.obj) (N := Hof (GM (JI i) F.obj.obj)) rfl u (Hm (Gi (JI i) F.obj.obj)) rfl ?_ h
  exact (Category.comp_id _).trans hη

/-- **STEP 9 (b).** Each triangulated and linear quasi-inverse of `M ↦ M J` on `D` is the spherical twist in `S_i`. -/
theorem isTwist_So (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (Φ : DQ Q ⥤ DQ Q) (hΦ : IsQInv i Φ) : IsTwist (So Q i) Φ := by
  obtain ⟨h1, h2, h3, ⟨u⟩⟩ := hΦ
  refine ⟨h1, h2, h3, etaOf (inD Q) (GI i) (Gη (gam Q) (JI i)) Φ u, fun E => ?_⟩
  exact clause_of i hl hB hP hF E (Φ.obj E) (isoOf (inD Q) (GI i) Φ u E) _ (etaOf_map (inD Q) (GI i) (Gη (gam Q) (JI i)) Φ u E)

end Quiver

end TWIST

end
