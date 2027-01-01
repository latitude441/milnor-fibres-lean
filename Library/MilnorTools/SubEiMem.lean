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
public import Library.MilnorTools.MapTID

@[expose] public section

/-!
# A finite homogeneous basis of the cohomology of `M / M J`

HAND PROOF. `M` is a right module with a differential over the Ginzburg algebra of a quiver, `e_i` is the idempotent of the node `i`, and `J` is the kernel of the projection to the component `ℂ e_i`. Let `V = {y : dy ∈ M J}`, `N = M J + dM` and `W = V / N`; `W` is the cohomology of `M / M J`.
(1) The maps `y ↦ y_q e_i` (the part of degree `q`, multiplied by `e_i`) commute with `d` up to the shift of the degree, so they keep `V` and `N` (`PP_d`, `PP_VV`, `PP_NN`). Also `y - y e_i ∈ M J` (`sub_ei_mem`), so `y` is the sum of its parts `y_q e_i` modulo `M J` (`sum_PP`). So `W` is the direct sum of the images `U_n` of the homogeneous elements of degree `-1 - n` with `y e_i = y` (`Un_indep`, `Un_top`, `Un_int`).
(2) `WW_fin`: if the cone of `M J → M` has finite-dimensional cohomology, so has `W`. A cocycle of the cone is a pair `(-dy, y)` with `y ∈ V` (`CJ_cyc`, `vC`), and each class of `W` comes from such a cocycle.
(3) `theta_ex`, `theta_equiv`: by the hypothesis `BetN` each `x` in degree `-1 - n` gives a closed map from `S_i[n]` to `M J`. Each map comes in this way, and the map is homotopic to 0 exactly if `x ∈ N`. The assignment is linear, because a closed map is determined by its values (`isBn_uniq`). So `U_n` is isomorphic to `Hom(S_i[n], M J)` in the homotopy category.
(4) `fam_of`: take a basis of each `U_n`. By (1) and (2) together they are a finite basis of `W`. Representatives in `V` are the family, and the statements on spanning and independence modulo `M J + dM` are those of the basis.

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

/-- the cone of the inclusion `M J → M`; it has the cohomology of `M / M J` -/
noncomputable abbrev CJ (i : Q) (M : Mdl (gam Q)) : Mdl (gam Q) := cone (Gi (JI i) M)

section Basis

variable (i : Q) (M : Mdl (gam Q))

/-- `V = {y : dy ∈ M J}` -/
noncomputable def VV : Submodule ℂ M := ((UJ (JI i) M).restrictScalars ℂ).comap M.differential

/-- `N = M J + dM` -/
noncomputable def NN : Submodule ℂ M := (UJ (JI i) M).restrictScalars ℂ ⊔ LinearMap.range M.differential

theorem mem_VV {y : M} : y ∈ VV i M ↔ M.differential y ∈ UJ (JI i) M := Iff.rfl

theorem mem_NN {y : M} : y ∈ NN i M ↔ ∃ a ∈ UJ (JI i) M, ∃ z : M, y = a + M.differential z := by
  unfold NN
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, _, ⟨z, rfl⟩, h⟩; exact ⟨a, ha, z, h.symm⟩
  · rintro ⟨a, ha, z, h⟩; exact ⟨a, ha, _, ⟨z, rfl⟩, h.symm⟩

theorem dec_smulC (q : ℤ) (c : ℂ) (y : M) : dec M q (c • y) = c • dec M q y := by
  unfold dec; rw [DirectSum.decompose_smul]; rfl

/-- the projector `y ↦ y_q e_i` -/
noncomputable def PP (q : ℤ) : M →ₗ[ℂ] M where
  toFun y := op (ei i) • dec M q y
  map_add' x y := by rw [dec_add, smul_add]
  map_smul' c y := by rw [dec_smulC, RingHom.id_apply, smul_comm]

theorem PP_apply (q : ℤ) (y : M) : PP i M q y = op (ei i) • dec M q y := rfl

theorem PP_UJ (q : ℤ) {y : M} (hy : y ∈ UJ (JI i) M) : PP i M q y ∈ UJ (JI i) M := Submodule.smul_mem _ _ (UJ_dec _ M _ hy)

theorem PP_d (q : ℤ) (y : M) : M.differential (PP i M q y) = PP i M (q + 1) (M.differential y) := by
  rw [PP_apply, PP_apply, M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), dec_d]

theorem PP_VV (q : ℤ) : ∀ y ∈ VV i M, PP i M q y ∈ VV i M := fun y hy => by
  rw [mem_VV, PP_d]; exact PP_UJ i M _ hy

theorem PP_NN (q : ℤ) : ∀ y ∈ NN i M, PP i M q y ∈ NN i M := fun y hy => by
  obtain ⟨a, ha, z, rfl⟩ := (mem_NN i M).1 hy
  refine (mem_NN i M).2 ⟨PP i M q a, PP_UJ i M q ha, PP i M (q - 1) z, ?_⟩
  rw [PP_d, sub_add_cancel, map_add]

theorem sub_ei_mem (y : M) : y - op (ei i) • y ∈ UJ (JI i) M := by
  have h1 : y - op (ei i) • y = op (1 - ei i) • y := by rw [MulOpposite.op_sub, sub_smul, op_one, one_smul]
  rw [h1]; exact UJ_mk _ M (show eps i (1 - ei i) = 0 by rw [map_sub, map_one, eps_self, sub_self]) y

/-- the `y` with BX for `M[-n]`: degree `-1 - n`, `y e_i = y`, `dy ∈ M J` -/
noncomputable def Vn (n : ℤ) : Submodule ℂ M where
  carrier := {y | y ∈ M.grading (-1 - n) ∧ op (ei i) • y = y ∧ M.differential y ∈ UJ (JI i) M}
  add_mem' {x y} hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by rw [smul_add, hx.2.1, hy.2.1], by rw [map_add]; exact Submodule.add_mem _ hx.2.2 hy.2.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, smul_zero _, by rw [map_zero]; exact Submodule.zero_mem _⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, by rw [smul_comm, hx.2.1], by rw [map_smul]; exact ((UJ (JI i) M).restrictScalars ℂ).smul_mem c hx.2.2⟩

theorem Vn_le (n : ℤ) : Vn i M n ≤ VV i M := fun _ h => h.2.2

theorem PP_mem {q n : ℤ} (hq : q = -1 - n) {y : M} (hy : y ∈ VV i M) : PP i M q y ∈ Vn i M n :=
  ⟨hq ▸ act_mem M (zero_add q) (ei_mem i) (SetLike.coe_mem _), by rw [PP_apply, ← act_mul, ei_mul], PP_VV i M q y hy⟩

theorem PP_self {n : ℤ} {y : M} (hy : y ∈ Vn i M n) : PP i M (-1 - n) y = y := by
  rw [PP_apply, show dec M (-1 - n) y = y from DirectSum.decompose_of_mem_same _ hy.1]; exact hy.2.1

theorem PP_ne {m q : ℤ} (hq : -1 - m ≠ q) {y : M} (hy : y ∈ Vn i M m) : PP i M q y = 0 := by
  rw [PP_apply, show dec M q y = 0 from DirectSum.decompose_of_mem_ne _ hy.1 hq, smul_zero]

/-- `y` is the sum of its parts `y_q e_i` modulo `M J` -/
theorem sum_PP (y : M) : ∃ s : Finset ℤ, y - ∑ q ∈ s, PP i M q y ∈ NN i M := by
  classical
  refine ⟨(DirectSum.decompose M.grading y).support, (mem_NN i M).2 ⟨_, sub_ei_mem i M y, 0, ?_⟩⟩
  rw [map_zero, add_zero]
  refine congrArg (y - ·) ?_
  conv_rhs => rw [← DirectSum.sum_support_decompose M.grading y, Finset.smul_sum]
  rfl

/-- `W = V / N`, the cohomology of `M / M J` -/
abbrev WW : Type := VV i M ⧸ (NN i M).comap (VV i M).subtype

/-- the class of an element of `V` -/
noncomputable abbrev cW : VV i M →ₗ[ℂ] WW i M := ((NN i M).comap (VV i M).subtype).mkQ

theorem cW_eq {J : Type} [Fintype J] (c : J → ℂ) (x : J → VV i M) (y : VV i M) : cW i M y = ∑ j, c j • cW i M (x j) ↔ y.1 - ∑ j, c j • (x j).1 ∈ NN i M := by
  have h1 : ∑ j, c j • cW i M (x j) = cW i M (∑ j, c j • x j) := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  rw [h1, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sub, map_sum]
  rfl

theorem cW_zero {J : Type} [Fintype J] (c : J → ℂ) (x : J → VV i M) : ∑ j, c j • cW i M (x j) = 0 ↔ ∑ j, c j • (x j).1 ∈ NN i M := by
  have h1 : ∑ j, c j • cW i M (x j) = cW i M (∑ j, c j • x j) := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sum]
  rfl

/-- the projector on the classes -/
noncomputable def PW (q : ℤ) : WW i M →ₗ[ℂ] WW i M :=
  Submodule.mapQ _ _ ((PP i M q).restrict (PP_VV i M q)) fun y hy => PP_NN i M q y.1 hy

theorem PW_apply (q : ℤ) (y : VV i M) : PW i M q (cW i M y) = cW i M ⟨PP i M q y.1, PP_VV i M q y.1 y.2⟩ := rfl

/-- the part of the degree `-1 - n` of `W` -/
noncomputable def Un (n : ℤ) : Submodule ℂ (WW i M) := ((Vn i M n).comap (VV i M).subtype).map (cW i M)

theorem mem_Un {n : ℤ} {w : WW i M} : w ∈ Un i M n ↔ ∃ y : VV i M, y.1 ∈ Vn i M n ∧ cW i M y = w := Iff.rfl

theorem Un_indep : iSupIndep (Un i M) := by
  refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun u hu hu' => ?_
  have h1 : ⨆ j, ⨆ (_ : j ≠ n), Un i M j ≤ LinearMap.ker (PW i M (-1 - n)) := iSup₂_le fun m hm w hw => by
    obtain ⟨y, hy, rfl⟩ := (mem_Un i M).1 hw
    rw [LinearMap.mem_ker, PW_apply]
    have : (⟨PP i M (-1 - n) y.1, PP_VV i M _ y.1 y.2⟩ : VV i M) = 0 := Subtype.ext (PP_ne i M (by omega) hy)
    rw [this, map_zero]
  have h2 := LinearMap.mem_ker.1 (h1 hu')
  obtain ⟨y, hy, rfl⟩ := (mem_Un i M).1 hu
  rw [PW_apply] at h2
  have : (⟨PP i M (-1 - n) y.1, PP_VV i M _ y.1 y.2⟩ : VV i M) = y := Subtype.ext (PP_self i M hy)
  rwa [this] at h2

theorem Un_top : ⨆ n, Un i M n = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨y, rfl⟩ := ((NN i M).comap (VV i M).subtype).mkQ_surjective w
  obtain ⟨s, hs⟩ := sum_PP i M y.1
  have h1 : cW i M y = ∑ q ∈ s, cW i M ⟨PP i M q y.1, PP_VV i M q y.1 y.2⟩ := by
    rw [← map_sum, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sub, map_sum]
    exact hs
  show cW i M y ∈ _
  rw [h1]
  refine Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem (-1 - q) ?_
  exact (mem_Un i M).2 ⟨_, PP_mem i M (by ring) y.2, rfl⟩

theorem Un_int : DirectSum.IsInternal (Un i M) := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨Un_indep i M, Un_top i M⟩

theorem CJ_d (a : UJ (JI i) M) (y : M) : (CJ i M).differential ((a, y) : UJ (JI i) M × M) = ((-(GM (JI i) M).differential a, a.1 + M.differential y) : UJ (JI i) M × M) :=
  (cone_differential_apply (Gi (JI i) M) (a, y)).trans (Prod.ext rfl (congrArg (· + M.differential y) (Gi_apply (JI i) M a)))

/-- the second component of a cocycle of the cone lies in `V` -/
theorem CJ_cyc {z : CJ i M} (hz : (CJ i M).differential z = 0) : (z : UJ (JI i) M × M).1.1 = -M.differential (z : UJ (JI i) M × M).2 := by
  have h1 : (z : UJ (JI i) M × M).1.1 + M.differential (z : UJ (JI i) M × M).2 = 0 := congrArg (fun t : UJ (JI i) M × M => t.2) ((CJ_d i M _ _).symm.trans hz)
  exact eq_neg_of_add_eq_zero_left h1

theorem CJ_VV {z : CJ i M} (hz : (CJ i M).differential z = 0) : (z : UJ (JI i) M × M).2 ∈ VV i M := by
  have h1 := (UJ (JI i) M).neg_mem (z : UJ (JI i) M × M).1.2
  rw [CJ_cyc i M hz, neg_neg] at h1
  exact h1

/-- the cocycle `(-dy, y)` for `y ∈ V` -/
noncomputable def vC (y : VV i M) : CJ i M := ((⟨-M.differential y.1, (UJ (JI i) M).neg_mem y.2⟩, y.1) : UJ (JI i) M × M)

theorem vC_d (y : VV i M) : (CJ i M).differential (vC i M y) = 0 := by
  refine (CJ_d i M _ _).trans (Prod.ext (Subtype.ext ?_) ?_)
  · show -M.differential (-M.differential y.1) = 0
    rw [map_neg, sq0, neg_zero, neg_zero]
  · show -M.differential y.1 + M.differential y.1 = 0
    exact neg_add_cancel _

/-- `W` is finite-dimensional if the cohomology of the cone is -/
theorem WW_fin (h : FinCoh (gam Q) (Hof (CJ i M))) : Module.Finite ℂ (WW i M) := by
  obtain ⟨V0, hV0, hz⟩ := (fin_iff (CJ i M)).1 h
  have : Module.Finite ℂ V0 := Module.Finite.iff_fg.2 hV0
  let K := LinearMap.ker (CJ i M).differential
  have h1 : Module.Finite ℂ (V0.comap K.subtype) := Module.Finite.of_injective (K.subtype.restrict (p := V0.comap K.subtype) (q := V0) fun x hx => hx) (fun a b hab => by
    apply Subtype.ext; apply Subtype.ext; exact congrArg (fun t : V0 => (t : CJ i M)) hab)
  let φ : K →ₗ[ℂ] VV i M :=
    { toFun := fun z => ⟨(z.1 : UJ (JI i) M × M).2, CJ_VV i M z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_surjective (((cW i M).comp φ).comp (V0.comap K.subtype).subtype) fun w => ?_
  obtain ⟨y, rfl⟩ := ((NN i M).comap (VV i M).subtype).mkQ_surjective w
  obtain ⟨u, hu, ⟨a, z⟩, hy⟩ := hz (vC i M y) (vC_d i M y)
  have huk : (CJ i M).differential u = 0 := by
    have h2 := vC_d i M y
    rw [hy, map_add, sq0, add_zero] at h2; exact h2
  refine ⟨⟨⟨u, huk⟩, hu⟩, ?_⟩
  show cW i M (φ ⟨u, huk⟩) = cW i M y
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine (mem_NN i M).2 ⟨-a.1, (UJ (JI i) M).neg_mem a.2, -z, ?_⟩
  have h3 : y.1 = (u : UJ (JI i) M × M).2 + (a.1 + M.differential z) := congrArg (fun t : UJ (JI i) M × M => t.2) (hy.trans (congrArg (u + ·) (CJ_d i M a z)))
  show (u : UJ (JI i) M × M).2 - y.1 = _
  rw [h3, map_neg]; abel

end Basis

section Theta

variable {i : Q} {M : Mdl (gam Q)}

/-- the values fix the closed map -/
theorem isBn_uniq {n : ℤ} {x : M} {b b' : Cl ((Sm i).shift n) (GM (JI i) M)} (h : IsBn i M n x b) (h' : IsBn i M n x b') : b = b' :=
  closedHom_ext fun ⟨w, u⟩ => Subtype.ext ((h w u).trans (h' w u).symm)

theorem isBn_add {n : ℤ} {x x' : M} {b b' : Cl ((Sm i).shift n) (GM (JI i) M)} (h : IsBn i M n x b) (h' : IsBn i M n x' b') : IsBn i M n (x + x') (b + b') := fun w u => by
  rw [closedHom_add, LinearMap.add_apply]
  refine (congrArg₂ (· + ·) (h w u) (h' w u)).trans ?_
  rw [map_add, smul_add, smul_add, smul_add]; abel

theorem isBn_smul {n : ℤ} {x : M} {b : Cl ((Sm i).shift n) (GM (JI i) M)} (c : ℂ) (h : IsBn i M n x b) : IsBn i M n (c • x) (c • b) := fun w u => by
  rw [closedHom_smul, LinearMap.smul_apply]
  refine (congrArg (c • ·) (h w u)).trans ?_
  rw [map_smul, smul_add, smul_comm c (op w.1), Units.smul_def, Units.smul_def, smul_comm c (((n.negOnePow : ℤˣ) : ℤ)), smul_comm c (op u.1)]

/-- `x ↦ [β_n(x)]` is a linear map onto `Hom(S_i[n], M J)` with the kernel `M J + dM` -/
theorem theta_ex (hB : BetN i M) (n : ℤ) : ∃ θ : Vn i M n →ₗ[ℂ] (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M)),
    (∀ x, ∃ b, IsBn i M n x.1 b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = θ x) ∧ Function.Surjective θ ∧ ∀ x, θ x = 0 ↔ x.1 ∈ NN i M := by
  choose b hb hb0 using fun x : Vn i M n => (hB n).2 x.1 x.2
  refine ⟨{ toFun := fun x => Hm (M := (Sm i).shift n) (N := GM (JI i) M) (b x)
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_ }, fun x => ⟨b x, hb x, rfl⟩, fun g => ?_, fun x => (hb0 x).trans (mem_NN i M).symm⟩
  · rw [isBn_uniq (hb (x + y)) (isBn_add (hb x) (hb y))]; exact Hm_add _ _
  · rw [isBn_uniq (hb (c • x)) (isBn_smul c (hb x))]; exact Hm_smul _ _
  · obtain ⟨x, b', hx, hb', rfl⟩ := (hB n).1 g
    exact ⟨⟨x, hx⟩, congrArg (fun t => Hm (M := (Sm i).shift n) (N := GM (JI i) M) t) (isBn_uniq (hb ⟨x, hx⟩) hb')⟩

/-- the degree part `U_n` of `W` is `Hom(S_i[n], M J)` -/
theorem theta_equiv (hB : BetN i M) (n : ℤ) : ∃ e : Un i M n ≃ₗ[ℂ] (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M)),
    ∀ (x : VV i M) (hx : x.1 ∈ Vn i M n), ∃ b, IsBn i M n x.1 b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = e ⟨cW i M x, (mem_Un i M).2 ⟨x, hx, rfl⟩⟩ := by
  obtain ⟨θ, h1, h2, h3⟩ := theta_ex hB n
  let ρ : Vn i M n →ₗ[ℂ] Un i M n := ((cW i M).comp (Submodule.inclusion (Vn_le i M n))).codRestrict (Un i M n) fun y => (mem_Un i M).2 ⟨⟨y.1, Vn_le i M n y.2⟩, y.2, rfl⟩
  have hρ : Function.Surjective ρ := fun ⟨w, hw⟩ => by
    obtain ⟨y, hy, rfl⟩ := (mem_Un i M).1 hw
    exact ⟨⟨y.1, hy⟩, rfl⟩
  have hk : LinearMap.ker ρ = LinearMap.ker θ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h3]
    constructor
    · intro h
      have h4 : cW i M ⟨y.1, Vn_le i M n y.2⟩ = 0 := congrArg Subtype.val h
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h4
    · intro h
      refine Subtype.ext ?_
      show cW i M ⟨y.1, Vn_le i M n y.2⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact h
  let e := (ρ.quotKerEquivOfSurjective hρ).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans (θ.quotKerEquivOfSurjective h2))
  refine ⟨e, fun x hx => ?_⟩
  obtain ⟨b, hb, hb'⟩ := h1 ⟨x.1, hx⟩
  refine ⟨b, hb, hb'.trans ?_⟩
  have h4 : (ρ.quotKerEquivOfSurjective hρ).symm (ρ ⟨x.1, hx⟩) = (LinearMap.ker ρ).mkQ ⟨x.1, hx⟩ := (LinearEquiv.symm_apply_eq _).2 rfl
  show _ = (θ.quotKerEquivOfSurjective h2) ((Submodule.quotEquivOfEq _ _ hk) ((ρ.quotKerEquivOfSurjective hρ).symm (ρ ⟨x.1, hx⟩)))
  rw [h4]; rfl

end Theta

/-- **STEP 9 (b), the finite homogeneous basis**, the text of ob-lean-twtri -/
theorem fam_of : FAM Q := fun i M hN hM => by
  classical
  have := WW_fin i M hM
  let b (n : ℤ) := Module.finBasis ℂ (Un i M n)
  let B := (Un_int i M).collectedBasis b
  have hB (p) : B p = (b p.1 p.2 : WW i M) := congrFun ((Un_int i M).collectedBasis_coe b) p
  have hfin : Finite (Σ n : ℤ, Fin (Module.finrank ℂ (Un i M n))) := Module.Finite.finite_basis B
  have hx (n : ℤ) (p : Fin (Module.finrank ℂ (Un i M n))) : ∃ y : VV i M, y.1 ∈ Vn i M n ∧ cW i M y = (b n p : WW i M) := (mem_Un i M).1 (b n p).2
  choose x hx1 hx2 using hx
  choose e he using fun n => theta_equiv hN n
  refine ⟨fun n => Module.finrank ℂ (Un i M n), fun n => (b n).map (e n), fun n p => (x n p).1, ?_, fun n k => ⟨hx1 n k, ?_⟩, ?_⟩
  · refine (Set.finite_range fun p : (Σ n : ℤ, Fin (Module.finrank ℂ (Un i M n))) => p.1).subset fun n hn => ?_
    exact ⟨⟨n, ⟨0, Nat.pos_of_ne_zero hn⟩⟩, rfl⟩
  · obtain ⟨g, hg, hg'⟩ := he n (x n k) (hx1 n k)
    refine ⟨g, hg, hg'.trans ((congrArg (e n) (Subtype.ext (hx2 n k))).trans ((b n).map_apply (e n) k).symm)⟩
  · intro hF
    refine ⟨fun m hm => ?_, fun c hc => ?_⟩
    · have h1 : cW i M ⟨m, hm⟩ = ∑ p, B.repr (cW i M ⟨m, hm⟩) p • cW i M (x p.1 p.2) := by
        refine (B.sum_repr _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
        rw [hB, hx2]
      exact ⟨fun p => B.repr (cW i M ⟨m, hm⟩) p, (mem_NN i M).1 ((cW_eq i M _ _ _).1 h1)⟩
    · have h2 := (cW_zero i M c fun p : (Σ n : ℤ, Fin (Module.finrank ℂ (Un i M n))) => x p.1 p.2).2 ((mem_NN i M).2 hc)
      refine Fintype.linearIndependent_iff.1 B.linearIndependent c (Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2)
      rw [hB, hx2]

end Key

end TWIST

end
