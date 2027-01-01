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
public import Library.MilnorTools.AcyclicOfFinrank
public import Library.MilnorTools.ValZeroInv

@[expose] public section

/-!
# The spherical functor at a vertex takes the simple module to its shift by two

HAND PROOF. `Γ` is the differential graded algebra of a quiver `Q` with the double arrows and a loop `t_v` of degree `-2` at each vertex; `i` is a vertex without a loop in `Q`. `S_i` is the cone with the elements `(w, u)`, where `u` is in `e_i Γ` and `w` is in the
right ideal `I_i` of the elements of `e_i Γ` that have no constant term at `i`, with the differential `D(w, u) = (-dw, w + du)`. `S_i J` is the image of `S_i` under the functor `G`. (1) `κ` is the coefficient of `t_i`: the right linear map on the ideal of the arrows with `t_v b ↦ e_i e_v b` and `c b ↦ 0` for the double arrows `c`. It has degree 2, its values are in `e_i Γ`, and it commutes with `d`,
because `d t_v` has degree `-1` and so has no coefficient at `t_i` (`kap_d_arrow`, `kap_d`). (2) The element `X = D(t_i, 0) = (-d t_i, t_i)` is in `S_i J` (`X2_U`): the elements `(u - t_i κ(u), 0)` are in `S_i J` (`rho_mem`). This is shown on the arrows (`rho_arrow`); here the hypothesis that `i` has no loop is used.
(3) Let `φ(w, u) = (t_i, 0) w + (-d t_i, t_i) u`, a map from `S_i[2]` to `S_i J`, and `ψ(w, u) = (κ(w), κ(u))`, a map back. Both commute with the differentials, by (1) and (2). (4) `ψ φ = 1`, because `κ(t_i b) = e_i b` and `κ(d t_i b) = 0`. (5) `1 - φ ψ = D k + k D` with `k(w, u) = (u - t_i κ(u), 0)`: both components are a
direct calculation with the Leibniz rule for `d(t_i b)` (`phi_psi`). So `φ` and `ψ` are inverse up to homotopy, and `G S_i ≅ S_i[2]` (`gs`). (6) `gsd`: each simple object at `i` is isomorphic to `S_i`, so `G S ≅ S[2]`. The functor commutes with the shift, so `G(S_i[-2]) ≅ S_i`, and `S` is in the image of `G`.

FIDELITY. A support file. It states no printed result. The hypothesis that `Q` has no loop at `i` is in the statements `GS` and `GSD`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace GSI

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the values on the arrows: `t_v ↦ e_i e_v`, and 0 on the double arrows -/
noncomputable def nt (i : Q) : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → Gm Q
  | _, _, .double _ => 0
  | _, _, .loop v => ei i * ei v

theorem nt_mem (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), nt i j k e ∈ Gr Q (ginzburgThreeDegree (Q := Q) e + 2)
  | _, _, .double _ => Submodule.zero_mem _
  | _, _, .loop v => by
    have h := SetLike.mul_mem_graded (ei_mem i) (ei_mem v)
    rw [ginzburgThreeDegree_loop v]
    exact h

theorem nt_r (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), nt i j k e * ei (Q := Q) j = nt i j k e
  | _, _, .double _ => zero_mul _
  | _, _, .loop v => by
    show ei i * ei v * ei v = ei i * ei v
    rw [mul_assoc, ei_mul]

theorem nt_l (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), ei i * nt i j k e = nt i j k e
  | _, _, .double _ => mul_zero _
  | _, _, .loop v => by
    show ei i * (ei i * ei v) = ei i * ei v
    rw [← mul_assoc, ei_mul]

theorem nt_dmul (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q), dG Q (nt i j k e * b) = nt i j k e * dG Q b
  | _, _, .double _, b => by
    show dG Q (0 * b) = 0 * dG Q b
    rw [zero_mul, zero_mul, map_zero]
  | _, _, .loop v, b => by
    show dG Q (ei i * ei v * b) = ei i * ei v * dG Q b
    rw [mul_assoc, d_ei_mul, d_ei_mul, mul_assoc]

theorem nt_sgn (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q), ((ginzburgThreeDegree (Q := Q) e).negOnePow : ℤˣ) • (nt i j k e * b) = nt i j k e * b
  | _, _, .double _, b => by
    show _ • ((0 : Gm Q) * b) = 0 * b
    rw [zero_mul, Units.smul_def, zsmul_zero]
  | _, _, .loop v, b => by
    have h3 : ((-2 : ℤ).negOnePow : ℤˣ) = 1 := rfl
    rw [ginzburgThreeDegree_loop v, h3, one_smul]

/-- the coefficient of `t_i`: the linear map with `t_v b ↦ e_i e_v b` and `c b ↦ 0` for the double arrows `c` -/
noncomputable def kap (i : Q) : Gm Q →ₗ[ℂ] Gm Q := Kf (N := reg (gam Q)) (nt i)

theorem kap_arrow (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q) : kap i (ofArrow e * b) = nt i j k e * b := by
  refine (Kf_arrow (N := reg (gam Q)) (nt i) e b).trans ?_
  show nt i j k e * (ei (Q := Q) j * b) = _
  rw [← mul_assoc, nt_r]

theorem kap_arrow1 (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : kap i (ofArrow e) = nt i j k e := by
  have := kap_arrow i e 1
  rwa [mul_one, mul_one] at this

/-- (a) right linear on the right ideal of the arrows -/
theorem kap_mul (i : Q) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) (b : Gm Q) : kap i (x * b) = kap i x * b := Kf_smul (N := reg (gam Q)) (nt i) hx b

/-- (b) degree +2 -/
theorem kap_mem (i : Q) {p : ℤ} {x : Gm Q} (hx : x ∈ Gr Q p) : kap i x ∈ Gr Q (p + 2) := by
  have h1 := Kf_mem (N := (reg (gam Q)).shift 3) (nt i) (fun j k e => by
    rw [shift_grading]
    have := nt_mem i e
    rwa [show ginzburgThreeDegree (Q := Q) e + 2 = ginzburgThreeDegree (Q := Q) e - 1 + 3 by ring] at this) hx
  rw [shift_grading, show p + -1 + 3 = p + 2 by ring] at h1
  exact h1

/-- (c) the values are in `e_i Γ` -/
theorem kap_l (i : Q) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) : ei i * kap i x = kap i x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, k, e, rfl⟩ := hx; rw [kap_arrow1, nt_l]
  | zero => rw [map_zero, mul_zero]
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy]
  | smul c x hx' hx =>
    show ei i * kap i (x * c.unop) = kap i (x * c.unop)
    rw [kap_mul i hx', ← mul_assoc, hx]

theorem Z0_le : Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)) ≤ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) :=
  Submodule.span_mono fun _ ⟨j, k, e, h, _⟩ => ⟨j, k, e, h⟩

/-- (d) `d t_v` has no coefficient at `t_i`: the degree is 1 -/
theorem kap_d_arrow (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), kap i (dG Q (ofArrow e)) = 0
  | _, _, .double a => (congrArg _ (d_double a)).trans (map_zero _)
  | _, _, .loop v => gr_pos (p := -2 + 1 + 2) (by norm_num) (kap_mem i ((gam Q).map_mem (loop_mem v)))

/-- (e) at `e b` for an arrow `e` -/
theorem kap_d_mul (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q) : kap i (dG Q (ofArrow e * b)) = dG Q (nt i j k e * b) := by
  have h1 := (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e) b
  have h2 : kap i (dG Q (ofArrow e) * b) = 0 := by
    rw [kap_mul i (Z0_le (d_arrow_mem e)), kap_d_arrow, zero_mul]
  have h3 : ∀ (s : ℤˣ) (x : Gm Q), kap i (s • x) = s • kap i x := fun s x => by rw [Units.smul_def, Units.smul_def, map_zsmul]
  rw [h1, map_add, h2, zero_add, h3, kap_arrow, nt_sgn, nt_dmul]

/-- (e) the coefficient commutes with the differential -/
theorem kap_d (i : Q) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) : kap i (dG Q x) = dG Q (kap i x) := by
  have h : ∀ b, kap i (dG Q (x * b)) = dG Q (kap i (x * b)) := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, k, e, rfl⟩ := hx; intro b; rw [kap_d_mul, kap_arrow]
    | zero => intro b; rw [zero_mul, map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => intro b; rw [add_mul, map_add, map_add, map_add, map_add, hx, hy]
    | smul c x _ hx => intro b; show kap i (dG Q (x * c.unop * b)) = dG Q (kap i (x * c.unop * b)); rw [mul_assoc, hx]
  have := h 1
  rwa [mul_one] at this

/-- the loop `t_i` -/
noncomputable abbrev tl (i : Q) : Gm Q := ofArrow (GinzburgHom.loop i)

theorem kap_t (i : Q) (b : Gm Q) : kap i (tl i * b) = ei i * b := by
  rw [kap_arrow]
  show ei i * ei i * b = _
  rw [ei_mul]

theorem kap_dt (i : Q) (b : Gm Q) : kap i (dG Q (tl i) * b) = 0 := by
  rw [kap_mul i (Z0_le (d_arrow_mem _)), kap_d_arrow, zero_mul]

end Quiver

end GSI

end

section

namespace GSI

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem d_tl_mul (i : Q) (b : Gm Q) : dG Q (tl i * b) = dG Q (tl i) * b + tl i * dG Q b := by
  have h1 := (gam Q).leibniz (loop_mem i) b
  have h3 : ((-2 : ℤ).negOnePow : ℤˣ) = 1 := rfl
  rw [h3, one_smul] at h1
  exact h1

/-- `t_i` as an element of `I_i` -/
noncomputable def tI (i : Q) : Im i := ⟨tl i, arrow_l i _ rfl, eps_arrow i _⟩

/-- the element `(t_i, 0)` of `S_i` -/
noncomputable def T3 (i : Q) : Sm i := ((tI i, 0) : Im i × Pm i)

/-- the class `(-d t_i, t_i)` of `S_i J`: it is `D (t_i, 0)`, and `(t_i, 0)` is not in `S_i J` -/
noncomputable def X2 (i : Q) : Sm i := (Sm i).differential (T3 i)

theorem T3_mem (i : Q) : T3 i ∈ (Sm i).grading (-3) := by
  rw [cone_grading]
  exact ⟨loop_mem i, Submodule.zero_mem _⟩

theorem X2_mem (i : Q) : X2 i ∈ (Sm i).grading (-2) := by
  have h : (Sm i).differential (T3 i) ∈ (Sm i).grading (-3 + 1) := (Sm i).isCurvedDGRightModule.isHomogeneous.map_mem (x := T3 i) (T3_mem i)
  rw [show (-3 + 1 : ℤ) = -2 by norm_num] at h
  exact h

theorem X2_d (i : Q) : (Sm i).differential (X2 i) = 0 := sq0 _ _

theorem X2_1 (i : Q) : (X2 i : Im i × Pm i).1.1 = -dG Q (tl i) :=
  congrArg (fun y : Im i × Pm i => y.1.1) (Sm_d i (tI i) 0)

theorem X2_2 (i : Q) : (X2 i : Im i × Pm i).2.1 = tl i := by
  refine (congrArg (fun y : Im i × Pm i => y.2.1) (Sm_d i (tI i) 0)).trans ?_
  show (closedHom (incl i) (tI i)).1 + dG Q 0 = _
  rw [incl_apply, map_zero, add_zero]; rfl

/-- step 2 (a): the two functionals that are 0 on `S_i J` -/
theorem U_eps (i : Q) {y : Sm i} (hy : y ∈ UJ (JI i) (Sm i)) : eps i (kap i (y : Im i × Pm i).1.1) = 0 ∧ eps i (y : Im i × Pm i).2.1 = 0 := by
  refine UJ_ind (JI i) (Sm i) (p := fun y => eps i (kap i (y : Im i × Pm i).1.1) = 0 ∧ eps i (y : Im i × Pm i).2.1 = 0) ?_ ?_ ?_ hy
  · intro a ha x
    have h1 : eps i a = 0 := ha
    show eps i (kap i ((x : Im i × Pm i).1.1 * a)) = 0 ∧ eps i ((x : Im i × Pm i).2.1 * a) = 0
    rw [kap_mul i (IU_le i (x : Im i × Pm i).1.2), map_mul, map_mul, h1, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  · show eps i (kap i 0) = 0 ∧ eps i 0 = 0
    rw [map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · intro x y hx hy
    show eps i (kap i ((x : Im i × Pm i).1.1 + (y : Im i × Pm i).1.1)) = 0 ∧ eps i ((x : Im i × Pm i).2.1 + (y : Im i × Pm i).2.1) = 0
    rw [map_add, map_add, map_add, hx.1, hy.1, hx.2, hy.2, add_zero]
    exact ⟨rfl, rfl⟩

/-- the map `u ↦ u - t_i κ(u)` of `I_i` -/
noncomputable def rho (i : Q) : IU i →ₗ[(Gm Q)ᵐᵒᵖ] IU i where
  toFun u := ⟨u.1 - tl i * kap i u.1, by
    refine ⟨?_, ?_⟩
    · rw [mul_sub, ← mul_assoc, u.2.1, arrow_l i _ rfl]
    · rw [map_sub, map_mul, u.2.2, eps_arrow, zero_mul, sub_zero]⟩
  map_add' u v := Subtype.ext (by
    show u.1 + v.1 - tl i * kap i (u.1 + v.1) = u.1 - tl i * kap i u.1 + (v.1 - tl i * kap i v.1)
    rw [map_add, mul_add]; abel)
  map_smul' c u := Subtype.ext (by
    show u.1 * c.unop - tl i * kap i (u.1 * c.unop) = (u.1 - tl i * kap i u.1) * c.unop
    rw [kap_mul i (IU_le i u.2), sub_mul, mul_assoc])

theorem rho_apply (i : Q) (u : IU i) : (rho i u).1 = u.1 - tl i * kap i u.1 := rfl

/-- step 2 (b) at an arrow into `i`; here "no loop at `i`" is used -/
theorem rho_arrow (i : Q) (hl : IsEmpty (i ⟶ i)) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), k = i → (((rho i (xe i e), 0) : Im i × Pm i) : Sm i) ∈ UJ (JI i) (Sm i)
  | j, k, .double a, hk => by
    have hj : i ≠ j := by
      rintro rfl
      subst hk
      rcases a with a | a <;> exact hl.elim a
    have h1 : ei i * (ofArrow (GinzburgHom.double a) : Gm Q) = ofArrow (GinzburgHom.double a) := arrow_l i (GinzburgHom.double a) hk
    have h2 : (rho i (xe i (GinzburgHom.double a))).1 = ofArrow (GinzburgHom.double a) := by
      rw [rho_apply]
      show ei i * ofArrow (GinzburgHom.double a) - tl i * kap i (ei i * ofArrow (GinzburgHom.double a)) = _
      rw [h1, kap_arrow1]
      show _ - tl i * 0 = _
      rw [mul_zero, sub_zero]
    have h3 := UJ_mk (JI i) (Sm i) (a := ei (Q := Q) j) (eps_ne hj) ((rho i (xe i (GinzburgHom.double a)), 0) : Im i × Pm i)
    have h4 : (op (ei (Q := Q) j) • (((rho i (xe i (GinzburgHom.double a)), 0) : Im i × Pm i) : Sm i) : Sm i) = ((rho i (xe i (GinzburgHom.double a)), 0) : Im i × Pm i) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (rho i (xe i (GinzburgHom.double a))).1 * ei (Q := Q) j = (rho i (xe i (GinzburgHom.double a))).1
        rw [h2]; exact arrow_r _
      · exact zero_mul _
    rwa [h4] at h3
  | _, _, .loop v, hk => by
    have hv : v = i := hk
    subst hv
    have h1 : rho v (xe v (GinzburgHom.loop v)) = 0 := Subtype.ext (by
      rw [rho_apply]
      show ei v * tl v - tl v * kap v (ei v * tl v) = 0
      rw [arrow_l v _ rfl, kap_arrow1]
      show tl v - tl v * (ei v * ei v) = 0
      rw [ei_mul]
      exact sub_eq_zero.2 (arrow_r _).symm)
    rw [h1]
    exact Submodule.zero_mem (UJ (JI v) (Sm v))

/-- step 2 (b): `(u - t_i κ(u), 0)` is in `S_i J` -/
theorem rho_mem (i : Q) (hl : IsEmpty (i ⟶ i)) (u : IU i) : (((rho i u, 0) : Im i × Pm i) : Sm i) ∈ UJ (JI i) (Sm i) := by
  let F : IU i →ₗ[(Gm Q)ᵐᵒᵖ] (Sm i ⧸ UJ (JI i) (Sm i)) := (UJ (JI i) (Sm i)).mkQ.comp ((LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)).comp (rho i))
  have h1 : F u = 0 := by
    refine I_ext i F (T := Ar Q) ?_ u (IU_le i u.2)
    rintro _ ⟨j, k, e, rfl⟩
    refine ⟨(xe i e).2, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
    by_cases hk : k = i
    · exact rho_arrow i hl e hk
    · have h2 : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
      show (((rho i (xe i e), 0) : Im i × Pm i) : Sm i) ∈ _
      rw [h2, map_zero]
      exact Submodule.zero_mem (UJ (JI i) (Sm i))
  exact (Submodule.Quotient.mk_eq_zero _).1 h1

/-- the element `(w, u)` of `S_i` -/
def mkS (i : Q) (w : Im i) (u : Pm i) : Sm i := ((w, u) : Im i × Pm i)

/-- step 2 (c): the class `(-d t_i, t_i)` is in `S_i J` -/
theorem X2_U (i : Q) (hl : IsEmpty (i ⟶ i)) : X2 i ∈ UJ (JI i) (Sm i) := by
  let dt : IU i := (Im i).differential (tI i)
  have h0 : dt.1 = dG Q (tl i) := rfl
  have h1 := rho_mem i hl (-dt)
  have h2 := UJ_mk (JI i) (Sm i) (a := tl i) (eps_arrow i _) (x0 i)
  have h3 : X2 i = mkS i (rho i (-dt)) 0 + op (tl i) • x0 i := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine (X2_1 i).trans ?_
      show _ = -dt.1 - tl i * kap i (-dt.1) + 0 * tl i
      have := kap_dt i 1
      rw [mul_one] at this
      rw [map_neg, h0, this, neg_zero, mul_zero, sub_zero, zero_mul, add_zero]
    · refine (X2_2 i).trans ?_
      show _ = 0 + ei i * tl i
      rw [zero_add, arrow_l i _ rfl]
  rw [h3]
  exact Submodule.add_mem _ h1 h2

/-- `φ(w, u) = (t_i, 0) w + (-d t_i, t_i) u` -/
noncomputable def phiL (i : Q) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm i where
  toFun y := op (y : Im i × Pm i).1.1 • T3 i + op (y : Im i × Pm i).2.1 • X2 i
  map_add' x y := by
    show op ((x : Im i × Pm i).1.1 + (y : Im i × Pm i).1.1) • T3 i + op ((x : Im i × Pm i).2.1 + (y : Im i × Pm i).2.1) • X2 i = _
    rw [MulOpposite.op_add, MulOpposite.op_add, add_smul, add_smul]; abel
  map_smul' c y := by
    show op ((y : Im i × Pm i).1.1 * c.unop) • T3 i + op ((y : Im i × Pm i).2.1 * c.unop) • X2 i = c • (_ + _)
    rw [op_mul, op_mul, op_unop, mul_smul, mul_smul, smul_add]

theorem phiL_apply (i : Q) (y : Sm i) : phiL i y = op (y : Im i × Pm i).1.1 • T3 i + op (y : Im i × Pm i).2.1 • X2 i := rfl

theorem phiL_1 (i : Q) (y : Sm i) : (phiL i y : Im i × Pm i).1.1 = tl i * (y : Im i × Pm i).1.1 - dG Q (tl i) * (y : Im i × Pm i).2.1 := by
  show tl i * (y : Im i × Pm i).1.1 + (X2 i : Im i × Pm i).1.1 * (y : Im i × Pm i).2.1 = _
  rw [X2_1, neg_mul, sub_eq_add_neg]

theorem phiL_2 (i : Q) (y : Sm i) : (phiL i y : Im i × Pm i).2.1 = tl i * (y : Im i × Pm i).2.1 := by
  show 0 * (y : Im i × Pm i).1.1 + (X2 i : Im i × Pm i).2.1 * (y : Im i × Pm i).2.1 = _
  rw [X2_2, zero_mul, zero_add]

theorem phiL_U (i : Q) (hl : IsEmpty (i ⟶ i)) (y : Sm i) : phiL i y ∈ UJ (JI i) (Sm i) :=
  Submodule.add_mem _ (UJ_mk (JI i) (Sm i) (y : Im i × Pm i).1.2.2 _) (Submodule.smul_mem _ _ (X2_U i hl))

/-- `φ` commutes with the differential -/
theorem phiL_d (i : Q) (y : Sm i) : (Sm i).differential (phiL i y) = phiL i ((Sm i).differential y) := by
  have h1 := (Sm i).isCurvedDGRightModule.leibniz (T3_mem i) (y : Im i × Pm i).1.1
  have h2 := (Sm i).isCurvedDGRightModule.leibniz (X2_mem i) (y : Im i × Pm i).2.1
  have s1 : ((-3 : ℤ).negOnePow : ℤˣ) = -1 := rfl
  have s2 : ((-2 : ℤ).negOnePow : ℤˣ) = 1 := rfl
  have e1 : ((Sm i).differential y : Im i × Pm i).1.1 = -dG Q (y : Im i × Pm i).1.1 := congrArg (fun z : Im i × Pm i => z.1.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)
  have e2 : ((Sm i).differential y : Im i × Pm i).2.1 = (y : Im i × Pm i).1.1 + dG Q (y : Im i × Pm i).2.1 := by
    refine (congrArg (fun z : Im i × Pm i => z.2.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)).trans ?_
    show (closedHom (incl i) _).1 + _ = _
    rw [incl_apply]; rfl
  rw [s1] at h1
  rw [s2, X2_d, smul_zero, zero_add, one_smul] at h2
  rw [phiL_apply, phiL_apply, map_add, h1, h2, e1, e2, MulOpposite.op_neg, MulOpposite.op_add, add_smul, neg_smul, Units.neg_smul, one_smul]
  show op _ • X2 i + _ + _ = _
  abel

end Quiver

end GSI

end

section

namespace GSI

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

/-- two closed maps that are inverse up to homotopy give an isomorphism -/
theorem iso_mk {M N : Mdl h} (f : Cl M N) (g : Cl N M) (h1 : ∃ k : Cm M M, ∀ x, x - closedHom g (closedHom f x) = M.differential (k.1 x) + k.1 (M.differential x))
    (h2 : ∃ k : Cm N N, ∀ x, x - closedHom f (closedHom g x) = N.differential (k.1 x) + k.1 (N.differential x)) : ∃ e : Hof M ≅ Hof N, e.hom = Hm f ∧ e.inv = Hm g := by
  have key {M N : Mdl h} (f : Cl M N) (g : Cl N M) (h1 : ∃ k : Cm M M, ∀ x, x - closedHom g (closedHom f x) = M.differential (k.1 x) + k.1 (M.differential x)) : Hm f ≫ Hm g = 𝟙 (Hof M) := by
    obtain ⟨k, hk⟩ := h1
    refine ((Hm_comp f g).symm.trans (Eq.symm ?_)).trans (Hm_id M)
    refine (quotient_map_eq_iff_exists_homotopy _ _).2 ⟨k, fun x => ?_⟩
    refine Eq.trans ?_ (hk x)
    exact congrArg₂ (· - ·) (LinearMap.congr_fun (closedHom_id M) x) (LinearMap.congr_fun (closedHom_comp f g) x)
  exact ⟨⟨Hm f, Hm g, key f g h1, key g f h2⟩, rfl, rfl⟩

variable (I : DGI 𝒜 d)

/-- `(M[n]) J = (M J)[n]`, with identity values -/
theorem GM_shift (M : Mdl h) (n : ℤ) : Nonempty (Hof (GM (h := h) I (M.shift n)) ≅ Hof ((GM I M).shift n)) := by
  let e : ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) (GM (h := h) I (M.shift n)) ≅ ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) ((GM I M).shift n) :=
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
  exact ⟨(dgClosedToHomotopy ℂ).mapIso e⟩

end Gen

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Main

variable (i : Q) (hl : IsEmpty (i ⟶ i))

/-- `φ : S_i[2] → S_i J` -/
noncomputable def phi : Cl ((Sm i).shift 2) (GM (JI i) (Sm i)) :=
  closedHomOf (M := (Sm i).shift 2) (N := GM (JI i) (Sm i)) (LinearMap.codRestrict (UJ (JI i) (Sm i)) (phiL i) (phiL_U i hl))
    (fun p x hx => by
      rw [shift_grading, cone_grading] at hx
      show phiL i x ∈ (Sm i).grading p
      exact Submodule.add_mem _ (act_mem (Sm i) (p := p + 2 + 1) (by ring) hx.1 (T3_mem i)) (act_mem (Sm i) (p := p + 2) (by ring) hx.2 (X2_mem i)))
    fun x => Subtype.ext (by
      show (Sm i).differential (phiL i x) = phiL i (((Sm i).shift 2).differential x)
      rw [shift_differential_apply, show ((2 : ℤ).negOnePow : ℤˣ) = 1 from rfl, one_smul]
      exact phiL_d i x)

theorem phi_apply (x : Sm i) : (closedHom (phi i hl) x : UJ (JI i) (Sm i)).1 = phiL i x :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := (Sm i).shift 2) (N := GM (JI i) (Sm i)) _ _ _) x)

/-- the second component of an element of `S_i J`, as an element of `I_i` -/
noncomputable def sI (x : UJ (JI i) (Sm i)) : IU i := ⟨(x.1 : Im i × Pm i).2.1, (x.1 : Im i × Pm i).2.2, (U_eps i x.2).2⟩

/-- `ψ(w, u) = (κ(w), κ(u))` -/
noncomputable def psiL : UJ (JI i) (Sm i) →ₗ[(Gm Q)ᵐᵒᵖ] Sm i where
  toFun x := ((⟨kap i (x.1 : Im i × Pm i).1.1, kap_l i (IU_le i (x.1 : Im i × Pm i).1.2), (U_eps i x.2).1⟩, ⟨kap i (x.1 : Im i × Pm i).2.1, kap_l i (IU_le i (sI i x).2)⟩) : Im i × Pm i)
  map_add' x y := Prod.ext (Subtype.ext (map_add (kap i) _ _)) (Subtype.ext (map_add (kap i) _ _))
  map_smul' c x := Prod.ext (Subtype.ext (kap_mul i (IU_le i (x.1 : Im i × Pm i).1.2) c.unop)) (Subtype.ext (kap_mul i (IU_le i (sI i x).2) c.unop))

theorem Sd_1 (y : Sm i) : ((Sm i).differential y : Im i × Pm i).1.1 = -dG Q (y : Im i × Pm i).1.1 :=
  congrArg (fun z : Im i × Pm i => z.1.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)

theorem Sd_2 (y : Sm i) : ((Sm i).differential y : Im i × Pm i).2.1 = (y : Im i × Pm i).1.1 + dG Q (y : Im i × Pm i).2.1 := by
  refine (congrArg (fun z : Im i × Pm i => z.2.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)).trans ?_
  show (closedHom (incl i) _).1 + _ = _
  rw [incl_apply]; rfl

theorem psiL_d (x : UJ (JI i) (Sm i)) : (Sm i).differential (psiL i x) = psiL i ((GM (JI i) (Sm i)).differential x) := by
  have h1 := kap_d i (IU_le i (x.1 : Im i × Pm i).1.2)
  have h2 := kap_d i (IU_le i (sI i x).2)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [Sd_1]
    show -dG Q (kap i (x.1 : Im i × Pm i).1.1) = kap i ((Sm i).differential x.1 : Im i × Pm i).1.1
    rw [Sd_1, map_neg, h1]
  · rw [Sd_2]
    show kap i (x.1 : Im i × Pm i).1.1 + dG Q (kap i (x.1 : Im i × Pm i).2.1) = kap i ((Sm i).differential x.1 : Im i × Pm i).2.1
    rw [Sd_2, map_add]; exact congrArg _ h2.symm

/-- `ψ : S_i J → S_i[2]` -/
noncomputable def psi : Cl (GM (JI i) (Sm i)) ((Sm i).shift 2) :=
  closedHomOf (M := GM (JI i) (Sm i)) (N := (Sm i).shift 2) (psiL i)
    (fun p x hx => by
      have h1 : x.1 ∈ (Sm i).grading p := hx
      rw [cone_grading] at h1
      rw [shift_grading, cone_grading]
      have h2 := kap_mem i (p := p + 1) (x := (x.1 : Im i × Pm i).1.1) h1.1
      rw [show p + 1 + 2 = p + 2 + 1 by ring] at h2
      exact ⟨h2, kap_mem i (p := p) (x := (x.1 : Im i × Pm i).2.1) h1.2⟩)
    fun x => by
      rw [shift_differential_apply, show ((2 : ℤ).negOnePow : ℤˣ) = 1 from rfl, one_smul]
      exact psiL_d i x

theorem psi_apply (x : UJ (JI i) (Sm i)) : closedHom (psi i) x = psiL i x :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := GM (JI i) (Sm i)) (N := (Sm i).shift 2) _ _ _) x

/-- `ψ φ = 1` -/
theorem psi_phi (y : Sm i) : closedHom (psi i) (closedHom (phi i hl) y) = y := by
  refine (psi_apply i _).trans (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · show kap i ((closedHom (phi i hl) y : UJ (JI i) (Sm i)).1 : Im i × Pm i).1.1 = _
    rw [phi_apply, phiL_1, map_sub, kap_t, kap_dt, sub_zero]; exact (y : Im i × Pm i).1.2.1
  · show kap i ((closedHom (phi i hl) y : UJ (JI i) (Sm i)).1 : Im i × Pm i).2.1 = _
    rw [phi_apply, phiL_2, kap_t]; exact (y : Im i × Pm i).2.2

/-- the homotopy `k(w, u) = (u - t_i κ(u), 0)` -/
noncomputable def kL : UJ (JI i) (Sm i) →ₗ[(Gm Q)ᵐᵒᵖ] UJ (JI i) (Sm i) where
  toFun x := ⟨((rho i (sI i x), 0) : Im i × Pm i), rho_mem i hl _⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add (rho i) (sI i x) (sI i y)) (add_zero _).symm)
  map_smul' c x := Subtype.ext (Prod.ext (map_smul (rho i) c (sI i x)) (smul_zero _).symm)

noncomputable def kC : Cm (GM (JI i) (Sm i)) (GM (JI i) (Sm i)) :=
  ⟨kL i hl, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => by
    have h1 : x.1 ∈ (Sm i).grading p := hx
    rw [cone_grading] at h1
    show (((rho i (sI i x), 0) : Im i × Pm i) : Sm i) ∈ (Sm i).grading (p + -1)
    rw [cone_grading]
    refine ⟨?_, Submodule.zero_mem _⟩
    have h2 : (x.1 : Im i × Pm i).2.1 ∈ Gr Q p := h1.2
    have h3 := SetLike.mul_mem_graded (loop_mem i) (kap_mem i h2)
    rw [show -2 + (p + 2) = p by ring] at h3
    show (rho i (sI i x)).1 ∈ Gr Q (p + -1 + 1)
    rw [show p + -1 + 1 = p by ring]
    exact Submodule.sub_mem _ h2 h3)⟩

/-- `1 - φ ψ = D k + k D` -/
theorem phi_psi (x : GM (JI i) (Sm i)) : x - closedHom (phi i hl) (closedHom (psi i) x) = (GM (JI i) (Sm i)).differential ((kC i hl).1 x) + (kC i hl).1 ((GM (JI i) (Sm i)).differential x) := by
  have h2 := kap_d i (IU_le i (sI i x).2)
  have h3 : dG Q (tl i * kap i (x.1 : Im i × Pm i).2.1) = _ := d_tl_mul i _
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · show (x.1 : Im i × Pm i).1.1 - ((closedHom (phi i hl) (closedHom (psi i) x) : UJ (JI i) (Sm i)).1 : Im i × Pm i).1.1 = ((Sm i).differential (((rho i (sI i x), 0) : Im i × Pm i) : Sm i) : Im i × Pm i).1.1 + (rho i (sI i ((GM (JI i) (Sm i)).differential x))).1
    rw [phi_apply, psi_apply, phiL_1, Sd_1]
    show (x.1 : Im i × Pm i).1.1 - (tl i * kap i (x.1 : Im i × Pm i).1.1 - dG Q (tl i) * kap i (x.1 : Im i × Pm i).2.1) =
      -dG Q ((x.1 : Im i × Pm i).2.1 - tl i * kap i (x.1 : Im i × Pm i).2.1) + (((Sm i).differential x.1 : Im i × Pm i).2.1 - tl i * kap i ((Sm i).differential x.1 : Im i × Pm i).2.1)
    rw [Sd_2, map_sub, h3, map_add, show kap i (dG Q (x.1 : Im i × Pm i).2.1) = _ from h2, mul_add]
    show _ - (_ - _ * _) = -(_ - (_ + tl i * dG Q (kap i (x.1 : Im i × Pm i).2.1))) + (_ - (_ + tl i * dG Q (kap i (x.1 : Im i × Pm i).2.1)))
    abel
  · show (x.1 : Im i × Pm i).2.1 - ((closedHom (phi i hl) (closedHom (psi i) x) : UJ (JI i) (Sm i)).1 : Im i × Pm i).2.1 = ((Sm i).differential (((rho i (sI i x), 0) : Im i × Pm i) : Sm i) : Im i × Pm i).2.1 + 0
    rw [phi_apply, psi_apply, phiL_2, Sd_2]
    show (x.1 : Im i × Pm i).2.1 - tl i * kap i (x.1 : Im i × Pm i).2.1 = (x.1 : Im i × Pm i).2.1 - tl i * kap i (x.1 : Im i × Pm i).2.1 + dG Q 0 + 0
    rw [map_zero, add_zero, add_zero]

/-- **`G S_i ≅ S_i[2]`**, with the two maps -/
theorem gs_maps : ∃ e : Hof (GM (JI i) (Sm i)) ≅ Hof ((Sm i).shift 2), e.hom = Hm (psi i) ∧ e.inv = Hm (phi i hl) :=
  iso_mk (psi i) (phi i hl) ⟨kC i hl, phi_psi i hl⟩ ⟨0, fun y => by
    rw [psi_phi i hl y, sub_self]
    show 0 = ((Sm i).shift 2).differential 0 + 0
    rw [map_zero, add_zero]⟩

end Main

end Quiver

end GSI

end

section

namespace GSI

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

def GS (i : Q) : Prop := IsEmpty (i ⟶ i) → Nonempty ((GI i).obj (Hof (Sm i)) ≅ (Hof (Sm i))⟦(2 : ℤ)⟧)

/-- **8 (a) for each simple object `S` of `D` at `i`**: `G S` is in `D`, `G S ≅ S[2]`, and `S` is in the image of `G` on `D` -/
def GSD (i : Q) : Prop := IsEmpty (i ⟶ i) → ∀ S : DQ Q, IsSimpleAt i S →
  (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj S.obj) ∧ Nonempty ((GI i).obj S.obj ≅ S.obj⟦(2 : ℤ)⟧) ∧ ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ S.obj)

/-- **`G S_i ≅ S_i[2]`** -/
theorem gs (i : Q) : GS i := fun hl => ⟨(gs_maps i hl).choose⟩

/-- `G (S_i[-2]) ≅ S_i` -/
theorem gs_neg (i : Q) (hl : IsEmpty (i ⟶ i)) : Nonempty ((GI i).obj (Hof ((Sm i).shift (-2))) ≅ Hof (Sm i)) := by
  obtain ⟨e⟩ := GM_shift (h := gam Q) (JI i) (Sm i) (-2)
  obtain ⟨e'⟩ := gs i hl
  exact ⟨e.trans (((shiftFunctor (Ho (gam Q)) (-2 : ℤ)).mapIso e').trans ((shiftShiftNeg (Hof (Sm i)) (2 : ℤ))))⟩

theorem gsd (i : Q) : GSD i := fun hl S hS => by
  obtain ⟨s⟩ := simple_unique hl hS (isSimpleAt_So i)
  have s' : S.obj ≅ Hof (Sm i) := (ObjectProperty.ι _).mapIso s
  obtain ⟨e⟩ := gs i hl
  have e2 : (GI i).obj S.obj ≅ S.obj⟦(2 : ℤ)⟧ := ((GI i).mapIso s').trans (e.trans ((shiftFunctor (Ho (gam Q)) (2 : ℤ)).mapIso s'.symm))
  obtain ⟨e'⟩ := gs_neg i hl
  exact ⟨(FinCoh (gam Q) ⊓ KProj (gam Q)).prop_of_iso e2.symm ((FinCoh (gam Q) ⊓ KProj (gam Q)).le_shift (2 : ℤ) _ S.property), ⟨e2⟩, (So Q i)⟦(-2 : ℤ)⟧, ⟨((GI i).mapIso (((FinCoh (gam Q) ⊓ KProj (gam Q)).ι.commShiftIso (-2 : ℤ)).app (So Q i))).trans (e'.trans s'.symm)⟩⟩

end Quiver

end GSI

end
