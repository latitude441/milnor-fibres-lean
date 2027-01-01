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
public import Library.MilnorTools.MapTID

@[expose] public section

/-!
# The kernel of the comparison map `β`

HAND PROOF. Let `J = J_i` be the ideal of the node `i`, `I_i` the kernel of `P_i → ℂ`, and `S_i` the cone of `I_i → P_i`. (1) `ff_inj`, `ff_surj`: the functor `M ↦ M J` is bijective on the maps from `P_i`; this is written for elements. (2) `bet_ex`: let `x` have degree `-1`, `x e_i = x` and `dx ∈ M J`. Then `β(x) : (w, u) ↦ x w + dx · u` is a closed map from `S_i` to `M J`.
(3) `bet_null`: if `x = a + dy` with `a ∈ M J`, then `β(x)` is the boundary of `(w, u) ↦ y w + a u`; take the homogeneous parts of `a` and `y` first. (4) `bet_sub`: let `β(x)` be the boundary of `k`, and put `a = k(0, e_i)`. Then `da = dx`, so `x - a` is closed. The bijection of (1) for the shift of `M` by `-1` gives `x - a ∈ M J + dM`.
(5) `betKer`: so `β(x)` is homotopic to 0 exactly if `x ∈ M J + dM`.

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

/-- one to one, on the elements: if `w ↦ m w` on `I_i` is the boundary of a homotopy with values in `F J`, then `m` is a boundary -/
theorem ff_inj {i : Q} {F : Mdl (gam Q)} (hF : KeyAt i i F) {m : F} (hm : m ∈ F.grading 0) (hd : F.differential m = 0) (hme : op (ei i) • m = m) (k : Cm (Im i) (GM (JI i) F))
    (hk : ∀ w : Im i, op w.1 • m = F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) : ∃ q ∈ F.grading (-1), op (ei i) • q = q ∧ F.differential q = m := by
  have h1 : Hm (Pc i m hm hd) = 0 := by
    refine hF.1 (Eq.trans (GF_map (JI i) (Pc i m hm hd)) (Eq.trans ?_ ((GI i).map_zero _ _).symm))
    refine (hm_zero_iff _).2 ⟨kpre (J2 i) k, fun x => Subtype.ext ?_⟩
    have h2 := hk (closedHom (J2 i) x)
    rw [J2_apply, differential_closedHom] at h2
    exact (Gc_Pc hm hd x).trans h2
  obtain ⟨k', hk'⟩ := (hm_zero_iff _).1 h1
  have h2 := hk' (eP i)
  rw [Pc_apply, eP_d, map_zero, add_zero] at h2
  have h3 : k'.1 (eP i) ∈ F.grading (0 + -1) := dgRightModuleCochains.map_mem k' (eP_mem i)
  rw [zero_add] at h3
  exact ⟨_, h3, (map_smul k'.1 (op (ei i)) (eP i)).symm.trans (congrArg k'.1 (eP_act i (eP i))), h2.symm.trans hme⟩

/-- onto, on the elements: each closed map `I_i → F J` is homotopic to `w ↦ m w` for a cocycle `m = m e_i` of degree 0 in `F` -/
theorem ff_surj {i : Q} {F : Mdl (gam Q)} (hF : KeyAt i i F) (f : Cl (Im i) (GM (JI i) F)) :
    ∃ m ∈ F.grading 0, op (ei i) • m = m ∧ F.differential m = 0 ∧ ∃ k : Cm (Im i) (GM (JI i) F),
      ∀ w : Im i, (closedHom f w).1 = op w.1 • m + (F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) := by
  obtain ⟨g, hg⟩ := hF.2 (Hm (J2 i ≫ f))
  obtain ⟨g, rfl⟩ := rep g
  obtain ⟨m, hm, hd, hme, rfl⟩ := Pc_all i g
  obtain ⟨k, hk⟩ : ∃ k : Cm (GM (JI i) (Pm i)) (GM (JI i) F), ∀ x, closedHom (J2 i ≫ f) x - closedHom (Gc (JI i) (Pc i m hm hd)) x = (GM (JI i) F).differential (k.1 x) + k.1 ((GM (JI i) (Pm i)).differential x) :=
    (quotient_map_eq_iff_exists_homotopy _ _).1 (hg.symm.trans (GF_map (JI i) (Pc i m hm hd)))
  refine ⟨m, hm, hme, hd, kpre (J1 i) k, fun w => ?_⟩
  have h1 := congrArg Subtype.val (hk (closedHom (J1 i) w))
  have h2 : closedHom (J2 i) (closedHom (J1 i) w) = w := Subtype.ext ((J2_apply i _).trans (J1_apply i w))
  have h3 : closedHom (J2 i ≫ f) (closedHom (J1 i) w) = closedHom f w := (LinearMap.congr_fun (closedHom_comp (J2 i) f) _).trans (congrArg (closedHom f) h2)
  rw [h3, differential_closedHom] at h1
  have h4 : (closedHom f w).1 - (closedHom (Gc (JI i) (Pc i m hm hd)) (closedHom (J1 i) w)).1 = F.differential (k.1 (closedHom (J1 i) w)).1 + (k.1 (closedHom (J1 i) ((Im i).differential w))).1 := h1
  rw [Gc_Pc, J1_apply, sub_eq_iff_eq_add'] at h4
  exact h4

/-- a closed map into `F J` from its values in `F` -/
theorem mkCl {i : Q} {L F : Mdl (gam Q)} (φ : L →ₗ[(Gm Q)ᵐᵒᵖ] F) (h1 : ∀ x, φ x ∈ UJ (JI i) F) (h2 : ∀ p x, x ∈ L.grading p → φ x ∈ F.grading p) (h3 : ∀ x, F.differential (φ x) = φ (L.differential x)) :
    ∃ g : Cl L (GM (JI i) F), ∀ x, (closedHom g x).1 = φ x :=
  ⟨closedHomOf (M := L) (N := GM (JI i) F) (φ.codRestrict (UJ (JI i) F) h1) (fun p x hx => h2 p x hx) fun x => Subtype.ext (h3 x),
    fun x => congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := L) (N := GM (JI i) F) _ _ _) x)⟩

/-- a homotopy with values in `F J` from its values in `F` -/
theorem mkCm {i : Q} {L F : Mdl (gam Q)} (φ : L →ₗ[(Gm Q)ᵐᵒᵖ] F) (h1 : ∀ x, φ x ∈ UJ (JI i) F) (h2 : ∀ p x, x ∈ L.grading p → φ x ∈ F.grading (p + -1)) :
    ∃ k : Cm L (GM (JI i) F), ∀ x, (k.1 x).1 = φ x :=
  ⟨⟨φ.codRestrict (UJ (JI i) F) h1, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => h2 p x hx)⟩, fun x => rfl⟩

/-- the right linear map `w ↦ x w` on a right ideal -/
noncomputable def lmul {F : Mdl (gam Q)} (U : Submodule (Gm Q)ᵐᵒᵖ (Gm Q)) (x : F) : U →ₗ[(Gm Q)ᵐᵒᵖ] F where
  toFun w := op w.1 • x
  map_add' a b := by
    show op (a.1 + b.1) • x = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' c a := by
    show op (a.1 * c.unop) • x = c • op a.1 • x
    rw [op_mul, op_unop, mul_smul]

/-- the map `(w, u) ↦ x w + y u` on `S_i` -/
noncomputable def two {i : Q} {F : Mdl (gam Q)} (x y : F) : (Im i × Pm i) →ₗ[(Gm Q)ᵐᵒᵖ] F := (lmul (IU i) x).coprod (lmul (PU i) y)

section Beta

variable {i : Q} {M : Mdl (gam Q)}

/-- the degrees of the two components in `S_i` -/
theorem Sm_gr {p : ℤ} {w : Im i} {u : Pm i} (h : (show Sm i from (w, u)) ∈ (Sm i).grading p) : w.1 ∈ Gr Q (p + 1) ∧ u.1 ∈ Gr Q p := by
  rw [cone_grading] at h; exact h

/-- **`β(x)` exists**: for `x` with BX there is a closed map `S_i → M J` with the values `(w, u) ↦ x w + dx u` -/
theorem bet_ex {x : M} (hx : BX i M x) : ∃ b : Cl (Sm i) (GM (JI i) M), IsBet i M x b := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have h0 : M.differential x ∈ M.grading 0 := M.isCurvedDGRightModule.isHomogeneous.map_mem (x := x) hx1
  obtain ⟨b, hb⟩ := mkCl (i := i) (L := Sm i) (F := M) (two x (M.differential x)) (fun ⟨w, u⟩ => Submodule.add_mem _ (UJ_mk _ M w.2.2 x) (Submodule.smul_mem _ _ hx3))
    (fun p ⟨w, u⟩ h => Submodule.add_mem _ (act_mem M (by ring) (Sm_gr h).1 hx1) (act_mem M (add_zero p) (Sm_gr h).2 h0)) fun ⟨w, u⟩ => by
      rw [Sm_d]
      show M.differential (op w.1 • x + op u.1 • M.differential x) = op (-dG Q w.1) • x + op ((closedHom (incl i) w).1 + dG Q u.1) • M.differential x
      rw [incl_apply, map_add, M.isCurvedDGRightModule.leibniz hx1, M.isCurvedDGRightModule.leibniz h0, sq0, smul_zero, zero_add, Int.negOnePow_zero, one_smul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
        MulOpposite.op_neg, neg_smul, MulOpposite.op_add, add_smul]
      abel
  exact ⟨b, fun w u => hb (w, u)⟩

end Beta

end Key

end TWIST

end

section

namespace TWIST

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Beta

variable {i : Q} {M : Mdl (gam Q)}

theorem x0_act (w : Im i) : ((0, ⟨w.1, w.2.1⟩) : Im i × Pm i) = op w.1 • ((0, eP i) : Im i × Pm i) := Prod.ext (smul_zero _).symm (Subtype.ext w.2.1.symm)

theorem Sm_d0 (w : Im i) : (Sm i).differential ((w, 0) : Im i × Pm i) = ((-(Im i).differential w, ⟨w.1, w.2.1⟩) : Im i × Pm i) := by
  rw [Sm_d, map_zero, add_zero]
  exact Prod.ext rfl (Subtype.ext (incl_apply i w))

theorem x0_mem (i : Q) : x0 i ∈ (Sm i).grading 0 := by rw [cone_grading]; exact ⟨Submodule.zero_mem _, ei_mem i⟩

theorem x0_e (i : Q) : op (ei i) • x0 i = x0 i := Prod.ext (smul_zero _) (eP_act i (eP i))

/-- if `x = a + dy` with `a ∈ M J`, then `β(x)` is the boundary of `(w, u) ↦ y w + a u` (for the homogeneous parts of `a` and `y`) -/
theorem bet_null {x : M} (hx : BX i M x) {b : Cl (Sm i) (GM (JI i) M)} (hb : IsBet i M x b) {a : M} (ha : a ∈ UJ (JI i) M) {y : M} (h : x = a + M.differential y) : Hm b = 0 := by
  obtain ⟨hx1, hx2, -⟩ := hx
  have h1 : x = op (ei i) • dec M (-1) a + M.differential (op (ei i) • dec M (-2) y) := by
    have h2 : dec M (-1) x = x := DirectSum.decompose_of_mem_same _ hx1
    have h3 : M.differential (dec M (-2) y) = dec M (-1) (M.differential y) := dec_d M (-2) y
    rw [M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), h3, ← smul_add, ← dec_add, ← h, h2, hx2]
  have ha1 : op (ei i) • dec M (-1) a ∈ M.grading (-1) := act_mem M (zero_add _) (ei_mem i) (SetLike.coe_mem _)
  have ha2 : op (ei i) • dec M (-1) a ∈ UJ (JI i) M := Submodule.smul_mem _ _ (UJ_dec _ M _ ha)
  have hy1 : op (ei i) • dec M (-2) y ∈ M.grading (-2) := act_mem M (zero_add _) (ei_mem i) (SetLike.coe_mem _)
  generalize op (ei i) • dec M (-1) a = a' at h1 ha1 ha2
  generalize op (ei i) • dec M (-2) y = y' at h1 hy1
  obtain ⟨K, hK⟩ := mkCm (i := i) (L := Sm i) (F := M) (two y' a') (fun ⟨w, u⟩ => Submodule.add_mem _ (UJ_mk _ M w.2.2 y') (Submodule.smul_mem _ _ ha2))
    fun p ⟨w, u⟩ h => Submodule.add_mem _ (act_mem M (by ring) (Sm_gr h).1 hy1) (act_mem M rfl (Sm_gr h).2 ha1)
  refine (hm_zero_iff _).2 ⟨K, fun ⟨w, u⟩ => Subtype.ext ((hb w u).trans ?_)⟩
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg M.differential (hK ((w, u) : Im i × Pm i))) (hK ((Sm i).differential ((w, u) : Im i × Pm i)))).symm
  rw [Sm_d]
  show _ = M.differential (op w.1 • y' + op u.1 • a') + (op (-dG Q w.1) • y' + op ((closedHom (incl i) w).1 + dG Q u.1) • a')
  rw [incl_apply, map_add, M.isCurvedDGRightModule.leibniz hy1, M.isCurvedDGRightModule.leibniz ha1, h1, map_add, sq0, add_zero, show (-1 : ℤ).negOnePow = -1 by simp, show (-2 : ℤ).negOnePow = 1 from Int.negOnePow_even _ (by decide),
    Units.neg_smul, one_smul, one_smul, MulOpposite.op_neg, neg_smul, MulOpposite.op_add, add_smul, smul_add]
  abel

/-- if `β(x)` is homotopic to 0, then `x ∈ M J + dM`, from the bijectivity on `P_i` for `M[-1]` -/
theorem bet_sub (hM : KeyAt i i (M.shift (-1))) {x : M} (hx : BX i M x) {b : Cl (Sm i) (GM (JI i) M)} (hb : IsBet i M x b) (h : Hm b = 0) : ∃ a ∈ UJ (JI i) M, ∃ y, x = a + M.differential y := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨k, hk⟩ := (hm_zero_iff _).1 h
  have hk' (z : Sm i) : (closedHom b z).1 = M.differential (k.1 z).1 + (k.1 ((Sm i).differential z)).1 := congrArg Subtype.val (hk z)
  let a : GM (JI i) M := k.1 (x0 i)
  have ha1 : a.1 ∈ M.grading (0 + -1) := dgRightModuleCochains.map_mem k (x0_mem i)
  have ha2 : M.differential a.1 = M.differential x := by
    have h1 := hk' (x0 i)
    have h2 : (closedHom b (x0 i)).1 = op (0 : Gm Q) • x + op (ei i) • M.differential x := hb 0 (eP i)
    rw [x0_cyc, map_zero, h2, op0, zero_add, ← M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hx2] at h1
    exact (h1.trans (add_zero _)).symm
  have ha3 : op (ei i) • a.1 = a.1 := congrArg Subtype.val ((map_smul k.1 (op (ei i)) (x0 i)).symm.trans (congrArg k.1 (x0_e i)))
  let k1 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] M := (UJ (JI i) M).subtype.comp (k.1.comp (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)))
  have hk1 (w : Im i) : op w.1 • (x - a.1) = M.differential (k1 w) - k1 ((Im i).differential w) := by
    have h1 := hk' ((w, 0) : Im i × Pm i)
    have h2 : (closedHom b ((w, 0) : Im i × Pm i)).1 = op w.1 • x + op (0 : Gm Q) • M.differential x := hb w 0
    have h3 : ((-(Im i).differential w, ⟨w.1, w.2.1⟩) : Im i × Pm i) = LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i) (-(Im i).differential w) + op w.1 • ((0, eP i) : Im i × Pm i) := by
      rw [← x0_act]; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have h4 : (k.1 ((Sm i).differential ((w, 0) : Im i × Pm i))).1 = -k1 ((Im i).differential w) + op w.1 • a.1 := by
      rw [Sm_d0, h3, ← map_neg k1]
      refine (congrArg Subtype.val (map_add k.1 (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i) (-(Im i).differential w)) (op w.1 • ((0, eP i) : Im i × Pm i)))).trans ?_
      exact congrArg (fun t : GM (JI i) M => k1 (-(Im i).differential w) + t.1) (map_smul k.1 (op w.1) (x0 i))
    have h5 : op w.1 • x = M.differential (k1 w) + (-k1 ((Im i).differential w) + op w.1 • a.1) := by
      rw [h2, op0, add_zero, h4] at h1; exact h1
    rw [smul_sub, h5]; abel
  obtain ⟨K, hK⟩ := mkCm (i := i) (L := Im i) (F := M.shift (-1)) (-k1) (fun w => (UJ (JI i) M).neg_mem (k.1 _).2) fun p w hw => by
    rw [shift_grading]
    have h1 : (k.1 ((w, 0) : Im i × Pm i)).1 ∈ M.grading (p + -1 + -1) := dgRightModuleCochains.map_mem k (show (show Sm i from ((w, 0) : Im i × Pm i)) ∈ (Sm i).grading (p + -1) by
      rw [cone_grading, neg_add_cancel_right]; exact ⟨hw, Submodule.zero_mem _⟩)
    exact Submodule.neg_mem _ h1
  have hs (z : M) : (M.shift (-1)).differential z = -M.differential z := by
    rw [shift_differential_apply, show (-1 : ℤ).negOnePow = -1 by simp, Units.neg_smul, one_smul]
  obtain ⟨q, -, -, hq⟩ := ff_inj hM (m := x - a.1) (by rw [shift_grading]; exact Submodule.sub_mem _ (by rwa [zero_add]) ha1) ((hs _).trans (by rw [map_sub, ha2, sub_self, neg_zero]))
    (show op (ei i) • (x - a.1) = x - a.1 by rw [smul_sub, hx2, ha3]) K fun w => by
      rw [hK, hK]
      refine (hk1 w).trans (Eq.trans ?_ (congrArg (· + -k1 ((Im i).differential w)) (hs (-k1 w))).symm)
      rw [map_neg, neg_neg, sub_eq_add_neg]
  refine ⟨a.1, a.2, -(show M from q), ?_⟩
  have h6 : -M.differential (show M from q) = x - a.1 := (hs q).symm.trans hq
  rw [map_neg, h6]; abel

end Beta

/-- **BetKer, the text of the interface**: step 9 (a), the kernel, from the bijectivity on `P_i` -/
theorem betKer (i : Q) (M : Mdl (gam Q)) (hM : FFP i i (Hof M)) : BetKer i M := fun x hx => by
  obtain ⟨b, hb⟩ := bet_ex hx
  exact ⟨b, hb, bet_sub (hM (-1)) hx hb, fun ⟨_, ha, _, h⟩ => bet_null hx hb ha h⟩

theorem bet_ker (i : Q) (M : Mdl (gam Q)) (hM : FFP i i (Hof M)) : BetKer i M := betKer i M hM

end Key

end TWIST

end
