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
public import Library.MilnorTools.TwoApply

@[expose] public section

/-!
# Each map from the simple module to M J comes from an element of M

HAND PROOF. `Γ` is the Ginzburg algebra of a finite quiver, `i` a node without a loop, `P = e_i Γ`, `I ⊆ P` the kernel of `P → S`, `J` the ideal of the inverse twist, and `S_i` the cone of the inclusion `I → P`. An element `x` of `M` of degree -1 with `x e_i = x` and
`dx ∈ M J` gives a map `β(x) : S_i → M J`, `(w, u) ↦ x w + dx u`. The main theorem `bet_onto_of` says that each closed map `g : S_i → M J` is homotopic to a `β(x)`, if the functor `N ↦ N J` is bijective on the maps `P → M[n]`. (1) Let `y₀ = g(0, e_i)`. It is a cycle of
degree 0. Let `g₁(w) = g(w, 0)`. Since `D(w, 0) = -(dw, 0) + (0, e_i) w` (`jS_d`), `d g₁(w) = -g₁(dw) + y₀ w`. (2) So the map `w ↦ y₀ w` on `I` is homotopic to 0 through `g₁`, and the injectivity (`ff_inj`) gives `z` of degree -1 with `z e_i = z` and `dz = y₀`. (3) The map
`g₂(w) = g₁(w) - z w` is closed as a map from `I` to `M J` shifted by -1. By the surjectivity (`ff_surj`) there are a cycle `m` and a homotopy `k` with `g₂(w) = m w - d k(w) + k(dw)`. (4) Put `x = z + m`. Then `dx = y₀ ∈ M J`, and `β(x)` exists by the hypothesis `hb`. With the
projection `(w, u) ↦ w`, the homotopy `k` becomes a homotopy on `S_i` between `β(x)` and `g`: by (1) and (3) the difference is `x w + y₀ u - g₁(w) - y₀ u = d k(w) - k(dw)`. (5) `bet_onto`: the maps `β(x)` exist (`bet_ex`), so the hypothesis `hb` is true. (6) `unitProof_BASIS`
puts this together with the statement on the kernel of `β` (`bet_ker`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace TWIST

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the inclusion `w ↦ (w, 0)` of `I_i` in `S_i` -/
noncomputable def jS (i : Q) : Im i →ₗ[(Gm Q)ᵐᵒᵖ] Sm i := LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)

/-- the projection `(w, u) ↦ w` -/
noncomputable def pS (i : Q) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Im i := LinearMap.fst (Gm Q)ᵐᵒᵖ (Im i) (Pm i)

theorem pS_apply (i : Q) (w : Im i) (u : Pm i) : pS i ((w, u) : Im i × Pm i) = w := rfl

theorem x0_actP (i : Q) (x : Pm i) : op x.1 • x0 i = ((0, x) : Im i × Pm i) :=
  Prod.ext (smul_zero _) (eP_act i x)

/-- `(w, u) = (w, 0) + (0, e_i) u` -/
theorem jS_dec (i : Q) (w : Im i) (u : Pm i) : (((w, u) : Im i × Pm i) : Sm i) = jS i w + op u.1 • x0 i := by
  rw [x0_actP]
  exact Prod.ext (add_zero w).symm (zero_add u).symm

/-- `D(w, 0) = -(dw, 0) + (0, e_i) w` -/
theorem jS_d (i : Q) (w : Im i) : (Sm i).differential (jS i w) = -jS i ((Im i).differential w) + op w.1 • x0 i := by
  refine (Sm_d i w 0).trans ?_
  rw [x0_actP i ⟨w.1, w.2.1⟩]
  refine Prod.ext (add_zero _).symm ?_
  show closedHom (incl i) w + (Pm i).differential 0 = -(0 : Pm i) + ⟨w.1, w.2.1⟩
  rw [map_zero, add_zero, neg_zero, zero_add]
  exact Subtype.ext (incl_apply i w)

theorem jS_mem (i : Q) {p : ℤ} {w : Im i} (hw : w ∈ (Im i).grading p) : jS i w ∈ (Sm i).grading (p + -1) := by
  rw [cone_grading]
  exact ⟨by rw [show (p + -1 + 1 : ℤ) = p by ring]; exact hw, Submodule.zero_mem _⟩

theorem pS_mem (i : Q) {p : ℤ} {x : Sm i} (hx : x ∈ (Sm i).grading p) : pS i x ∈ (Im i).grading (p + 1) := by
  rw [cone_grading] at hx
  exact hx.1

theorem pS_d (i : Q) (x : Sm i) : pS i ((Sm i).differential x) = -(Im i).differential (pS i x) := congrArg Prod.fst (cone_differential_apply (incl i) x)

/-- **BetOnto**, step 9 (a) of the route, from the existence of the maps `b` -/
theorem bet_onto_of {i : Q} {M : Mdl (gam Q)} (hb : ∀ x : M, BX i M x → ∃ b : Cl (Sm i) (GM (JI i) M), IsBet i M x b) (hF : FFP i i (Hof M)) : BetOnto i M := by
  intro g
  obtain ⟨g, rfl⟩ := rep (M := Sm i) (N := GM (JI i) M) g
  have hs (n : ℤ) (y : M) : (M.shift n).differential y = n.negOnePow • M.differential y := shift_differential_apply M n y
  have hs0 (y : M) : (M.shift 0).differential y = M.differential y := by rw [hs, Int.negOnePow_zero, one_smul]
  have hs1 (y : M) : (M.shift (-1)).differential y = -M.differential y := by rw [hs, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
  let y0 : M := (closedHom g (x0 i)).1
  let g1 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] M := (UJ (JI i) M).subtype.comp ((closedHom g).comp (jS i))
  have hg1 (w : Im i) : g1 w = (closedHom g (jS i w)).1 := rfl
  have hy0 : y0 ∈ M.grading 0 := closedHom_mem g (x0_mem i)
  have hy0d' : (GM (JI i) M).differential (closedHom g (x0 i)) = 0 := (differential_closedHom g (x0 i)).trans (by rw [x0_cyc, map_zero])
  have hy0d : M.differential y0 = 0 := congrArg Subtype.val hy0d'
  have hy0e : op (ei i) • y0 = y0 := congrArg Subtype.val ((map_smul (closedHom g) (op (ei i)) (x0 i)).symm.trans (congrArg (closedHom g) (x0_actP i (eP i))))
  have hg1d (w : Im i) : M.differential (g1 w) = -g1 ((Im i).differential w) + op w.1 • y0 := by
    refine (congrArg Subtype.val (differential_closedHom g (jS i w))).trans ?_
    rw [jS_d, map_add, map_neg, map_smul]; rfl
  have hg1m (p : ℤ) (w : Im i) (hw : w ∈ (Im i).grading p) : g1 w ∈ M.grading (p + -1) := closedHom_mem g (jS_mem i hw)
  obtain ⟨k1, hk1⟩ := mkCm (i := i) (L := Im i) (F := M.shift 0) g1 (fun w => (closedHom g (jS i w)).2) (fun p w hw => by rw [shift_grading, add_zero]; exact hg1m p w hw)
  obtain ⟨z, hz, hze, hzd⟩ : ∃ z : M, z ∈ (M.shift 0).grading (-1) ∧ op (ei i) • z = z ∧ (M.shift 0).differential z = y0 := ff_inj (F := M.shift 0) (hF 0) (m := y0) (by rw [shift_grading]; exact hy0) (by rw [hs0]; exact hy0d) hy0e k1 fun w => by
    rw [hk1, hk1, hs0, hg1d]; abel
  rw [shift_grading, add_zero] at hz
  rw [hs0] at hzd
  let μ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] M :=
    { toFun := fun x => op x.1 • z
      map_add' := fun x y => by
        show op (x.1 + y.1) • z = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • z = c • op x.1 • z
        rw [op_mul, op_unop, mul_smul] }
  have hμ (w : Im i) : μ w = op w.1 • z := rfl
  have hμd (w : Im i) : M.differential (μ w) = op w.1 • y0 - μ ((Im i).differential w) := by
    rw [hμ, hμ, M.isCurvedDGRightModule.leibniz hz, hzd, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg]; rfl
  obtain ⟨g2, hg2⟩ := mkCl (i := i) (L := Im i) (F := M.shift (-1)) (g1 - μ) (fun w => Submodule.sub_mem _ (closedHom g (jS i w)).2 (UJ_mk (JI i) M ((mem_JI i w.1).2 w.2.2) z))
    (fun p w hw => by rw [shift_grading]; exact Submodule.sub_mem _ (hg1m p w hw) (act_mem M rfl (show w.1 ∈ Gr Q p from hw) hz))
    (fun w => by
      rw [hs1, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hg1d, hμd]; abel)
  obtain ⟨m, hm, hme, hmd, k, hk⟩ : ∃ m : M, m ∈ (M.shift (-1)).grading 0 ∧ op (ei i) • m = m ∧ (M.shift (-1)).differential m = 0 ∧ ∃ k : Cm (Im i) (GM (JI i) (M.shift (-1))),
      ∀ w : Im i, (closedHom g2 w).1 = op w.1 • (show M.shift (-1) from m) + ((M.shift (-1)).differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) := ff_surj (F := M.shift (-1)) (hF (-1)) g2
  rw [shift_grading, zero_add] at hm
  rw [hs1, neg_eq_zero] at hmd
  have hk' (w : Im i) : g1 w - op w.1 • z = op w.1 • m + (-M.differential (show M from (k.1 w).1) + (show M from (k.1 ((Im i).differential w)).1)) := by
    have := (hg2 w).symm.trans (hk w)
    rw [hs1] at this
    exact this
  have hxd : M.differential (z + m) = y0 := by rw [map_add, hzd, hmd, add_zero]
  have hx : BX i M (z + m) := ⟨Submodule.add_mem _ hz hm, by rw [smul_add]; exact congrArg₂ (· + ·) hze hme, by rw [hxd]; exact (closedHom g (x0 i)).2⟩
  obtain ⟨b, hb⟩ := hb _ hx
  refine ⟨z + m, b, hx, hb, (quotient_map_eq_iff_exists_homotopy _ _).2 ?_⟩
  obtain ⟨K, hK⟩ := mkCm (i := i) (L := Sm i) (F := M) ((UJ (JI i) M).subtype.comp ((show Im i →ₗ[(Gm Q)ᵐᵒᵖ] UJ (JI i) M from k.1).comp (pS i))) (fun x => (k.1 (pS i x)).2) (fun p x hx => by
    have h1 : (k.1 (pS i x)).1 ∈ (M.shift (-1)).grading (p + 1 + -1) := dgRightModuleCochains.map_mem k (pS_mem i hx)
    rw [shift_grading, show (p + 1 + -1 + -1 : ℤ) = p + -1 by ring] at h1
    exact h1)
  have hK' (x : Sm i) : (K.1 x).1 = (k.1 (pS i x)).1 := hK x
  refine ⟨K, fun x => Subtype.ext ?_⟩
  obtain ⟨w, u⟩ := x
  have h1 : (closedHom g ((w, u) : Im i × Pm i)).1 = g1 w + op u.1 • y0 := by
    refine (congrArg (fun t : Sm i => (closedHom g t).1) (jS_dec i w u)).trans ?_
    show (closedHom g (jS i w + op u.1 • x0 i)).1 = _
    rw [map_add, map_smul]; rfl
  have h2 : (K.1 ((Sm i).differential ((w, u) : Im i × Pm i))).1 = -(k.1 ((Im i).differential w)).1 := by
    rw [hK', pS_d, pS_apply, map_neg]; rfl
  show (closedHom b ((w, u) : Im i × Pm i)).1 - (closedHom g ((w, u) : Im i × Pm i)).1 = M.differential (K.1 ((w, u) : Im i × Pm i)).1 + (K.1 ((Sm i).differential ((w, u) : Im i × Pm i))).1
  rw [h2, hK', pS_apply, hb w u, h1, hxd, smul_add, sub_eq_iff_eq_add.1 (hk' w)]
  abel

theorem bet_onto (i : Q) (M : Mdl (gam Q)) (hF : FFP i i (Hof M)) : BetOnto i M := bet_onto_of (fun _ hx => bet_ex hx) hF

variable (Q) in
theorem unitProof_BASIS : BASIS Q := fun i _ M hF => ⟨bet_onto i M hF, bet_ker i M hF⟩

end Key

end TWIST

end
