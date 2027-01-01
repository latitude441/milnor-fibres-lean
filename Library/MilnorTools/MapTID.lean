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
public import Library.MilnorTools.ValZeroInv

@[expose] public section

/-!
# Maps from the projective modules and the ideal at a vertex without loop

HAND PROOF of `key` and `keys`. The algebra is the graded path algebra of a finite quiver `Q` with the arrows of `Q`, their duals and a loop `t_i` of degree `-2` at each vertex `i`. Its differential has `d t_i = ∑ ± s* s`, the sum over the arrows and dual arrows `s` that start at `i` (`d_tl`). `J` is the ideal of the elements whose coefficient at `e_i` is `0`, `G` is the functor `F ↦ F J`, and `P_j`, `S_k` are the projective and the simple modules. The theorem says: if `Q` has no loop at `i`, then `G` is bijective on the maps in the homotopy category from `P_j` to each module `F` with the property (*), in particular to the shifts of `S_k`.
1. The property (*) of `F` is: if `m t_i + ∑ n_s s = 0`, the sum over the double arrows `s` that start at `i`, then `m e_i = 0` and all `n_s e_k = 0`. It holds for the algebra, because a path that starts at `i` has a unique first arrow (`star_alg`). It goes to submodules, cones and shifts (`star_sub`, `star_cone`, `star_shift`). So it holds for `P_k`, `S_k` and the kernel `I_i` of `P_i → S_i` (`step4`).
2. `G P_j = P_j` for `j ≠ i`, and `G P_i = I_i` (`UJ_Pm_ne`, `UJ_Pm_i`).
3. A closed map from `P_j` to `F` is `x ↦ m x` for a cocycle `m = m e_j` of degree `0` (`Pc_all`), and it is homotopic to `0` if `m` is a boundary (`Pc_zero`). So for `j ≠ i` the value at `e_j` shows that `G` is injective and surjective.
4. Let `j = i`. Injective (`key_inj`): a homotopy on `I_i` with values in `F J` is written at `t_i` and at the arrows with the form of step 1 (`UJ_rep`). The equation for `d t_i` and (*) then give an element `q` with `d q = m`.
5. Surjective (`key_surj`): let `f : I_i → F J` be closed. Write `f(t_i) = m t_i + ∑ n_s s` with homogeneous `m`, `n_s`. Because there is no loop at `i`, the elements `± n_s` can be prescribed as the values of a homotopy on the double arrows into `i`. After a change by its boundary, `f(t_i) = m t_i`. The equation for `d t_i` and (*) give `d m = 0` and `f(s*) = m s*`. A linear map on `I_i` is determined by its values on `t_i` and the elements `s*` (`Im_ext`). So `f` is `w ↦ m w` up to homotopy.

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

/-- the loop `t_i` of degree -2 -/
noncomputable abbrev tl (i : Q) : Gm Q := ofArrow (GinzburgHom.loop i)

/-- the double arrow `s : j → k` (an arrow of `Q` or a dual arrow) -/
noncomputable abbrev db {j k : Q} (s : (j ⟶ k) ⊕ (k ⟶ j)) : Gm Q := ofArrow (GinzburgHom.double s)

def Star (i : Q) (F : Mdl (gam Q)) : Prop :=
  ∀ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s = 0 → op (ei i) • m = 0 ∧ ∀ k s, op (ei k) • n k s = 0

/-- the functor `G = (- · J)` is bijective on the maps from `P_j` to `F` in the homotopy category -/
def KeyAt (i j : Q) (F : Mdl (gam Q)) : Prop := Function.Bijective fun f : Hof (Pm j) ⟶ Hof F => (GI i).map f

variable (Q) in
/-- **STEP 2.** `G P_j = P_j` for `j ≠ i` and `G P_i = I_i`, as submodules of `P_j`; so `G P_j` is K-projective for each `j`. -/
def STEP2 : Prop := ∀ i : Q,
  (∀ j, j ≠ i → ∃ e : Hof (GM (JI i) (Pm j)) ≅ Hof (Pm j), e.hom = Hm (Gi (JI i) (Pm j))) ∧
  (∃ e : Hof (GM (JI i) (Pm i)) ≅ Hof (Im i), e.hom ≫ Hm (incl i) = Hm (Gi (JI i) (Pm i))) ∧
  ∀ j, KProj (gam Q) (Hof (GM (JI i) (Pm j)))

variable (Q) in
/-- **STEP 4.** (*) holds for `P_k`, `I_k`, `S_k`, and it goes to the shifts. -/
def STEP4 : Prop := ∀ i k : Q, Star i (Pm k) ∧ Star i (Im k) ∧ Star i (Sm k) ∧ ∀ (F : Mdl (gam Q)) (n : ℤ), Star i F → Star i (F.shift n)

variable (Q) in
/-- **STEP 3 (KEY).** No loop at `i`: for each `F` with (*) and each `j` the map `Hom(P_j, F) → Hom(G P_j, G F)` is bijective. -/
def KEY : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ F : Mdl (gam Q), Star i F → ∀ j, KeyAt i j F

end Key

end TWIST

end

section

namespace TWIST

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the sign of the double arrow `s` that starts at `i` in `d t_i` -/
def sg {i k : Q} : (i ⟶ k) ⊕ (k ⟶ i) → ℂ
  | .inl _ => -1
  | .inr _ => 1

theorem sg_sq {i k : Q} : ∀ s : (i ⟶ k) ⊕ (k ⟶ i), sg s * sg s = 1
  | .inl _ => by simp [sg]
  | .inr _ => by simp [sg]

/-- the degree of a double arrow -/
def dgs {i k : Q} : (i ⟶ k) ⊕ (k ⟶ i) → ℤ
  | .inl _ => 0
  | .inr _ => -1

theorem deg_db {i k : Q} : ∀ s : (i ⟶ k) ⊕ (k ⟶ i), ginzburgThreeDegree (Q := Q) (GinzburgHom.double s) = dgs s
  | .inl a => ginzburgThreeDegree_double_inl a
  | .inr a => ginzburgThreeDegree_double_inr a

theorem dgs_swap {i k : Q} : ∀ s : (i ⟶ k) ⊕ (k ⟶ i), dgs s.swap + dgs s = -1
  | .inl _ => by simp [dgs]
  | .inr _ => by simp [dgs]

theorem db_mem {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : db s ∈ Gr Q (dgs s) := by
  have := ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) (GinzburgHom.double s)
  rwa [deg_db s] at this

theorem db_r {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : db s * ei i = db s := arrow_r (Q := Q) (GinzburgHom.double s)

theorem db_l {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : ei k * db s = db s := arrow_l (Q := Q) k (GinzburgHom.double s) rfl

theorem tl_r (i : Q) : tl i * ei i = tl i := arrow_r (Q := Q) (GinzburgHom.loop i)

theorem tl_l (i : Q) : ei i * tl i = tl i := arrow_l (Q := Q) i (GinzburgHom.loop i) rfl

/-- `d t_i = ∑ ± s* s`, `s` over the double arrows that start at `i` -/
theorem d_tl (i : Q) : dG Q (tl i) = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), sg s • (db s.swap * db s) := by
  refine (d_loop i).trans ?_
  rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type, map_sum, map_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
  · rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]
    exact (neg_one_smul ℂ _).symm
  · rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]
    exact (one_smul ℂ _).symm

/-- the arrows of the Ginzburg quiver that start at `i`: the loop and the double arrows -/
def outE (i : Q) : Unit ⊕ (Σ k : Q, (i ⟶ k) ⊕ (k ⟶ i)) ≃ (Σ k : GinzburgQuiver Q, (show GinzburgQuiver Q from i) ⟶ k) where
  toFun
    | .inl _ => ⟨i, GinzburgHom.loop i⟩
    | .inr ⟨k, s⟩ => ⟨k, GinzburgHom.double s⟩
  invFun
    | ⟨_, .loop _⟩ => .inl ()
    | ⟨k, .double s⟩ => .inr ⟨k, s⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl
  right_inv
    | ⟨_, .loop _⟩ => rfl
    | ⟨_, .double _⟩ => rfl

/-- the paths that start at `i` are free on the first arrow -/
theorem star_alg (i : Q) (m : Gm Q) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → Gm Q) (h : m * tl i + ∑ k, ∑ s, n k s * db s = 0) : m * ei i = 0 ∧ ∀ k s, n k s * ei k = 0 := by
  classical
  let : Fintype (Σ k : GinzburgQuiver Q, (show GinzburgQuiver Q from i) ⟶ k) := Fintype.ofEquiv _ (outE i)
  let f : (Σ k : GinzburgQuiver Q, (show GinzburgQuiver Q from i) ⟶ k) → Gm Q := fun a => Sum.elim (fun _ => m) (fun x => n x.1 x.2) ((outE i).symm a)
  have hf (x) : f (outE i x) = Sum.elim (fun _ => m) (fun x => n x.1 x.2) x := by
    show Sum.elim _ _ ((outE i).symm (outE i x)) = _
    rw [Equiv.symm_apply_apply]
  have h1 : ∑ a, f a * ofArrow a.2 = 0 := by
    rw [← (outE i).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
    refine Eq.trans ?_ h
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_unique, hf]; rfl
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hf]; rfl
  have h2 := sum_mul_ofArrow_eq_zero_iff.1 h1
  refine ⟨?_, fun k s => ?_⟩
  · have := h2 (outE i (.inl ()))
    rwa [hf] at this
  · have := h2 (outE i (.inr ⟨k, s⟩))
    rwa [hf] at this

/-- the left ideal of the arrows that start at `i` -/
def LI (i : Q) (y : Gm Q) : Prop := ∃ (m : Gm Q) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → Gm Q), y = m * tl i + ∑ k, ∑ s, n k s * db s

theorem LI_zero (i : Q) : LI i 0 := ⟨0, fun _ _ => 0, by simp⟩

theorem LI_add {i : Q} {x y : Gm Q} : LI i x → LI i y → LI i (x + y) := by
  rintro ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
  refine ⟨m + m', fun k s => n k s + n' k s, ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]; abel

theorem LI_mul {i : Q} (a : Gm Q) {x : Gm Q} : LI i x → LI i (a * x) := by
  rintro ⟨m, n, rfl⟩
  refine ⟨a * m, fun k s => a * n k s, ?_⟩
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem LI_smul {i : Q} (c : ℂ) {x : Gm Q} (h : LI i x) : LI i (c • x) := by
  have := LI_mul (c • (1 : Gm Q)) h
  rwa [smul_mul_assoc, one_mul] at this

theorem LI_db {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : LI i (db s) := by
  classical
  refine ⟨0, Function.update (fun _ _ => 0) k (Function.update (fun _ => 0) s 1), ?_⟩
  rw [zero_mul, zero_add, Finset.sum_eq_single k, Finset.sum_eq_single s, Function.update_self, Function.update_self, one_mul]
  · intro t _ ht; rw [Function.update_self, Function.update_of_ne ht, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl; rw [Function.update_of_ne hl]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem LI_tl (i : Q) : LI i (tl i) := ⟨1, fun _ _ => 0, by rw [one_mul]; simp only [zero_mul, Finset.sum_const_zero, add_zero]⟩

theorem LI_arrow (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), LI i ((ofArrow e : Gm Q) * ei i)
  | j, k, .double s => by
    by_cases hj : j = i
    · subst hj
      exact (db_r (Q := Q) s).symm ▸ LI_db (Q := Q) s
    · rw [arrow_r0 i _ hj]; exact LI_zero i
  | j, _, .loop _ => by
    by_cases hj : j = i
    · subst hj
      exact (tl_r (Q := Q) j).symm ▸ LI_tl (Q := Q) j
    · rw [arrow_r0 i _ hj]; exact LI_zero i

/-- `x e_i` lies in the left ideal of the arrows that start at `i`, up to the coefficient of `e_i` -/
theorem LI_all (i : Q) (x : Gm Q) : LI i (x * ei i - eps i x • ei i) := by
  induction x using induction_linear with
  | zero => simpa using LI_zero i
  | add x y hx hy =>
    have := LI_add hx hy
    rwa [show x * ei i - eps i x • ei i + (y * ei i - eps i y • ei i) = (x + y) * ei i - eps i (x + y) • ei i by rw [add_mul, map_add, add_smul]; abel] at this
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, smul_mul_assoc, smul_assoc, ← smul_sub]
    refine LI_smul c ?_
    obtain ⟨a, b, p⟩ := y
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath]
      by_cases ha : a = i
      · subst ha
        have h1 : ei (Q := Q) a * ei (Q := Q) a - eps (Q := Q) a (ei (Q := Q) a) • ei (Q := Q) a = 0 := by
          rw [eps_self (Q := Q) a, one_smul, sub_eq_zero]; exact ei_mul (Q := Q) a
        exact h1.symm ▸ LI_zero (Q := Q) a
      · have h1 : (vertexIdempotent ℂ a : Gm Q) * ei i - eps i (vertexIdempotent ℂ a) • ei i = 0 := by
          rw [show eps i (vertexIdempotent ℂ a) = 0 from eps_ne (Q := Q) (Ne.symm ha), zero_smul, sub_zero]; exact vertexIdempotent_mul_vertexIdempotent_of_ne ha
        rw [h1]; exact LI_zero _
    | cons p e ih =>
      rw [← ofArrow_mul_ofPath, map_mul, eps_arrow, zero_mul, zero_smul, sub_zero]
      have h1 := LI_add (LI_mul (ofArrow e) ih) (LI_smul (eps i (ofPath ⟨a, _, p⟩)) (LI_arrow i e))
      rwa [mul_sub, mul_smul_comm, sub_add_cancel, ← mul_assoc] at h1

theorem LI_of (i : Q) {x : Gm Q} (hx : eps i x = 0) : LI i (x * ei i) := by
  have := LI_all i x
  rwa [hx, zero_smul, sub_zero] at this

theorem star_reg (i : Q) : Star i (reg (gam Q)) := fun m n h => star_alg i m n h

theorem star_sub {i : Q} {M : Mdl (gam Q)} (h : Star i M) (U : Submodule (Gm Q)ᵐᵒᵖ M) (hU : ∀ p, ∀ x ∈ U, (DirectSum.decompose M.grading x p : M) ∈ U) (hd : ∀ x ∈ U, M.differential x ∈ U) :
    Star i (sub M U hU hd) := by
  intro m n h0
  have h1 := h m.1 (fun k s => (n k s).1) (by
    have := congrArg (U.subtype) h0
    rw [map_add, map_sum] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sum]; rfl)
  exact ⟨Subtype.ext h1.1, fun k s => Subtype.ext (h1.2 k s)⟩

theorem star_cone {i : Q} {M N : Mdl (gam Q)} (hM : Star i M) (hN : Star i N) (f : Cl M N) : Star i (cone f) := by
  intro m n h0
  have h1 := hM (m : M × N).1 (fun k s => (n k s : M × N).1) (by
    have := congrArg (LinearMap.fst (Gm Q)ᵐᵒᵖ M N) h0
    rw [map_zero, map_add, map_sum] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sum]; rfl)
  have h2 := hN (m : M × N).2 (fun k s => (n k s : M × N).2) (by
    have := congrArg (LinearMap.snd (Gm Q)ᵐᵒᵖ M N) h0
    rw [map_zero, map_add, map_sum] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sum]; rfl)
  exact ⟨Prod.ext h1.1 h2.1, fun k s => Prod.ext (h1.2 k s) (h2.2 k s)⟩

theorem star_shift {i : Q} {M : Mdl (gam Q)} (hM : Star i M) (n : ℤ) : Star i (M.shift n) := fun m k h => hM m k h

/-- **STEP 4** -/
theorem step4 : STEP4 Q := fun i k => ⟨star_sub (star_reg i) _ _ _, star_sub (star_reg i) _ _ _, star_cone (star_sub (star_reg i) _ _ _) (star_sub (star_reg i) _ _ _) _, fun _ n h => star_shift h n⟩

/-- `e_j ∈ G P_j` if `j ≠ i` -/
theorem ej_mem {i j : Q} (hj : j ≠ i) (F : Mdl (gam Q)) {x : F} (hx : op (ei j) • x = x) : x ∈ UJ (JI i) F := by
  rw [← hx]; exact UJ_mk _ F (eps_ne hj.symm) x

theorem UJ_Pm_ne {i j : Q} (hj : j ≠ i) (x : Pm j) : x ∈ UJ (JI i) (Pm j) := by
  have h1 : x = op x.1 • (⟨ei j, ei_mul j⟩ : Pm j) := Subtype.ext (show x.1 = ei j * x.1 from x.2.symm)
  rw [h1]
  exact Submodule.smul_mem _ _ (ej_mem hj (Pm j) (Subtype.ext (ei_mul j)))

theorem UJ_Pm_i (i : Q) (x : Pm i) : x ∈ UJ (JI i) (Pm i) ↔ eps i x.1 = 0 := by
  constructor
  · intro hx
    refine UJ_ind (JI i) (Pm i) (p := fun x => eps i x.1 = 0) (fun a ha x => ?_) (map_zero _) (fun x y hx hy => ?_) hx
    · show eps i (x.1 * a) = 0
      rw [map_mul, show eps i a = 0 from ha, mul_zero]
    · show eps i (x.1 + y.1) = 0
      rw [map_add, hx, hy, add_zero]
  · intro hx
    have h1 : x = op x.1 • (⟨ei i, ei_mul i⟩ : Pm i) := Subtype.ext (show x.1 = ei i * x.1 from x.2.symm)
    rw [h1]; exact UJ_mk _ _ hx _

end Key

end TWIST

end

section

namespace TWIST

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the map `I_i → G P_i`, the identity on the elements -/
noncomputable def J1 (i : Q) : Cl (Im i) (GM (JI i) (Pm i)) :=
  closedHomOf (M := Im i) (N := GM (JI i) (Pm i))
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, (UJ_Pm_i i _).2 x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (fun p x hx => hx) fun x => rfl

theorem J1_apply (i : Q) (x : Im i) : (closedHom (J1 i) x).1.1 = x.1 :=
  congrArg (fun t : GM (JI i) (Pm i) => t.1.1) (LinearMap.congr_fun (closedHom_closedHomOf (M := Im i) (N := GM (JI i) (Pm i)) _ _ _) x)

/-- the map `G P_i → I_i`, the identity on the elements -/
noncomputable def J2 (i : Q) : Cl (GM (JI i) (Pm i)) (Im i) :=
  closedHomOf (M := GM (JI i) (Pm i)) (N := Im i)
    { toFun := fun x => ⟨x.1.1, x.1.2, (UJ_Pm_i i _).1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (fun p x hx => hx) fun x => rfl

theorem J2_apply (i : Q) (x : GM (JI i) (Pm i)) : (closedHom (J2 i) x).1 = x.1.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := GM (JI i) (Pm i)) (N := Im i) _ _ _) x)

section Maps

variable {F : Mdl (gam Q)}

/-- the closed map `x ↦ m x` from `P_j`, for a cocycle `m` of degree 0 -/
noncomputable def Pc (j : Q) (m : F) (hm : m ∈ F.grading 0) (hd : F.differential m = 0) : Cl (Pm j) F :=
  closedHomOf (M := Pm j) (N := F)
    { toFun := fun x => op x.1 • m
      map_add' := fun x y => by
        show op (x.1 + y.1) • m = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • m = c • op x.1 • m
        rw [op_mul, op_unop, mul_smul] }
    (fun p x hx => act_mem F (add_zero p) (show x.1 ∈ Gr Q p from hx) hm)
    fun x => by
      show F.differential (op x.1 • m) = op (dG Q x.1) • m
      rw [F.isCurvedDGRightModule.leibniz hm, hd, smul_zero, zero_add, Int.negOnePow_zero, one_smul]

theorem Pc_apply (j : Q) (m : F) (hm : m ∈ F.grading 0) (hd : F.differential m = 0) (x : Pm j) : closedHom (Pc j m hm hd) x = op x.1 • m :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := Pm j) (N := F) _ _ _) x

/-- the generator `e_j` of `P_j` -/
noncomputable def eP (j : Q) : Pm j := ⟨ei j, ei_mul j⟩

theorem eP_act (j : Q) (x : Pm j) : op x.1 • eP j = x := Subtype.ext (show ei j * x.1 = x.1 from x.2)

theorem eP_d (j : Q) : (Pm j).differential (eP j) = 0 := Subtype.ext (d_ei j)

theorem eP_mem (j : Q) : eP j ∈ (Pm j).grading 0 := ei_mem j

/-- each closed map from `P_j` is `x ↦ m x` -/
theorem Pc_all (j : Q) (g : Cl (Pm j) F) : ∃ (m : F) (hm : m ∈ F.grading 0) (hd : F.differential m = 0), op (ei j) • m = m ∧ g = Pc j m hm hd := by
  refine ⟨closedHom g (eP j), closedHom_mem g (eP_mem j), (differential_closedHom g _).trans (by rw [eP_d, map_zero]), ?_, closedHom_ext fun x => ?_⟩
  · rw [← map_smul]; exact congrArg _ (eP_act j (eP j))
  · rw [Pc_apply, ← map_smul, eP_act]

/-- if `m = dq` then `x ↦ m x` is homotopic to 0 -/
theorem Pc_zero (j : Q) {m : F} (hm : m ∈ F.grading 0) (hd : F.differential m = 0) {q : F} (hq : q ∈ F.grading (-1)) (h : F.differential q = m) : Hm (Pc j m hm hd) = 0 := by
  let K : Pm j →ₗ[(Gm Q)ᵐᵒᵖ] F :=
    { toFun := fun x => op x.1 • q
      map_add' := fun x y => by
        show op (x.1 + y.1) • q = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • q = c • op x.1 • q
        rw [op_mul, op_unop, mul_smul] }
  refine (hm_zero_iff _).2 ⟨⟨K, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => act_mem F rfl (show x.1 ∈ Gr Q p from hx) hq)⟩, fun x => ?_⟩
  rw [Pc_apply, ← h]
  show _ = F.differential (op x.1 • q) + op (dG Q x.1) • q
  rw [F.isCurvedDGRightModule.leibniz hq, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]; abel

end Maps

/-- a homotopy after a closed map -/
noncomputable def kpre {L M N : Mdl (gam Q)} (a : Cl L M) (k : Cm M N) : Cm L N :=
  ⟨k.1.comp (closedHom a), dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => dgRightModuleCochains.map_mem k (closedHom_mem a hx))⟩

theorem dec_sum {ι : Type} (E : Mdl (gam Q)) (p : ℤ) (s : Finset ι) (f : ι → E) : dec E p (∑ x ∈ s, f x) = ∑ x ∈ s, dec E p (f x) :=
  map_sum (⟨⟨dec E p, dec_zero E p⟩, dec_add E p⟩ : E →+ E) f s

theorem act_mul {F : Mdl (gam Q)} (a b : Gm Q) (x : F) : op (a * b) • x = op b • op a • x := by rw [op_mul, mul_smul]

theorem UJ_rep0 {i : Q} {F : Mdl (gam Q)} {y : F} (hy : y ∈ UJ (JI i) F) :
    ∃ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), op (ei i) • y = op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s := by
  refine UJ_ind (JI i) F (p := fun y => ∃ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), op (ei i) • y = op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s) (fun a ha x => ?_) ?_ ?_ hy
  · obtain ⟨u, n, h⟩ := LI_of i ((mem_JI i a).1 ha)
    refine ⟨op u • x, fun k s => op (n k s) • x, ?_⟩
    rw [← act_mul, h, MulOpposite.op_add, add_smul, act_mul, Finset.op_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [Finset.op_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ => act_mul _ _ _
  · exact ⟨0, fun _ _ => 0, by simp⟩
  · rintro x y ⟨m, n, h⟩ ⟨m', n', h'⟩
    refine ⟨m + m', fun k s => n k s + n' k s, ?_⟩
    rw [smul_add, h, h']
    simp only [smul_add, Finset.sum_add_distrib]; abel

/-- a homogeneous element `y = y e_i` of `F J` is `m t_i + ∑ n_s s`, with `m = m e_i` and `n_s = n_s e_k` homogeneous -/
theorem UJ_rep {i : Q} {F : Mdl (gam Q)} {y : F} (hy : y ∈ UJ (JI i) F) {p : ℤ} (hp : y ∈ F.grading p) (he : op (ei i) • y = y) :
    ∃ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), m ∈ F.grading (p + 2) ∧ op (ei i) • m = m ∧ (∀ k s, n k s ∈ F.grading (p - dgs s) ∧ op (ei k) • n k s = n k s) ∧
      y = op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s := by
  obtain ⟨m, n, h⟩ := UJ_rep0 hy
  refine ⟨op (ei i) • dec F (p + 2) m, fun k s => op (ei k) • dec F (p - dgs s) (n k s), act_mem F (zero_add _) (ei_mem i) (SetLike.coe_mem _), by rw [← act_mul, ei_mul],
    fun k s => ⟨act_mem F (zero_add _) (ei_mem k) (SetLike.coe_mem _), by rw [← act_mul, ei_mul]⟩, ?_⟩
  have h1 : dec F p y = y := DirectSum.decompose_of_mem_same _ hp
  rw [he] at h
  rw [← h1, h, dec_add, dec_sum, dec_smul F (loop_mem i) (p + 2) p (by ring), ← act_mul, tl_l]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [dec_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dec_smul F (db_mem s) (p - dgs s) p (by ring), ← act_mul, db_l]

/-- the action of `d t_i` -/
theorem act_dtl {F : Mdl (gam Q)} (i : Q) (y : F) : op (dG Q (tl i)) • y = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • op (db s.swap) • y) := by
  rw [d_tl, Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [op_smul, smul_assoc, act_mul, smul_comm]

/-- the differential of `m t_i + ∑ n_s s` -/
theorem d_rep {F : Mdl (gam Q)} {i : Q} {p : ℤ} {m : F} (hm : m ∈ F.grading p) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F) :
    F.differential (op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s) = op (tl i) • F.differential m + ∑ k, ∑ s, op (db s) • (F.differential (n k s) + p.negOnePow • sg s • op (db s.swap) • m) := by
  rw [map_add, F.isCurvedDGRightModule.leibniz hm, act_dtl, map_sum, add_assoc]
  refine congrArg _ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [F.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_double s), smul_add, add_comm, smul_comm]

/-- `t_i` in `I_i` -/
noncomputable def tI (i : Q) : Im i := ⟨tl i, tl_l i, eps_arrow i _⟩

/-- the double arrow `s* : k → i` in `I_i`, for `s : i → k` -/
noncomputable def cI {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : Im i := ⟨db s.swap, db_l s.swap, eps_arrow i _⟩

theorem tI_mem (i : Q) : tI i ∈ (Im i).grading (-2) := loop_mem i

theorem tI_e (i : Q) : op (ei i) • tI i = tI i := Subtype.ext (tl_r i)

theorem cI_e {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : op (ei k) • cI s = cI s := Subtype.ext (db_r s.swap)

theorem tI_d (i : Q) : (Im i).differential (tI i) = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • cI s) := by
  refine Subtype.ext ((d_tl i).trans ?_)
  have h1 := map_sum (IU i).subtype (fun k => ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • cI s)) Finset.univ
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1.symm
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (map_sum (IU i).subtype _ _).symm
  show _ = (sg s • db s.swap) * db s
  rw [smul_mul_assoc]

/-- a right linear map on `d t_i` -/
theorem map_tI_d {i : Q} {N : Mdl (gam Q)} (φ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) : φ ((Im i).differential (tI i)) = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • φ (cI s)) := by
  rw [tI_d, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, LinearMap.map_smul_of_tower]

theorem xe_db {i j : Q} (r : (j ⟶ i) ⊕ (i ⟶ j)) : xe i (GinzburgHom.double r) = cI r.swap :=
  Subtype.ext ((arrow_l (Q := Q) i (GinzburgHom.double r) rfl).trans (by show db r = db r.swap.swap; rw [Sum.swap_swap]))

theorem xe_tl (i : Q) : xe i (GinzburgHom.loop i) = tI i := Subtype.ext (arrow_l (Q := Q) i (GinzburgHom.loop i) rfl)

theorem xe_zero {N : Mdl (gam Q)} : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k) (φ : Im (Q := Q) k →ₗ[(Gm Q)ᵐᵒᵖ] N) (h1 : φ (tI (Q := Q) k) = 0) (h2 : ∀ l (s : ((show Q from k) ⟶ l) ⊕ (l ⟶ (show Q from k))), φ (cI (Q := Q) s) = 0), φ (xe (Q := Q) k e) = 0
  | j, k, .double r, φ, _, h2 => (congrArg φ (xe_db (Q := Q) r)).trans (h2 _ _)
  | k, _, .loop _, φ, h1, _ => (congrArg φ (xe_tl (Q := Q) k)).trans h1

/-- a right linear map on `I_i` that is 0 on `t_i` and on the double arrows into `i` is 0 -/
theorem Im_ext {i : Q} {N : Mdl (gam Q)} (φ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) (h1 : φ (tI i) = 0) (h2 : ∀ k (s : (i ⟶ k) ⊕ (k ⟶ i)), φ (cI s) = 0) (x : Im i) : φ x = 0 := by
  refine I_ext i φ (T := Ar Q) ?_ x (IU_le i x.2)
  rintro _ ⟨j, k, e, rfl⟩
  refine ⟨(xe i e).2, ?_⟩
  show φ (xe i e) = 0
  by_cases hk : k = i
  · subst hk
    exact xe_zero e φ h1 h2
  · have : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
    rw [this, map_zero]

/-- one to one: if `w ↦ m w` on `I_i` is the boundary of a homotopy with values in `F J`, then `m` is a boundary -/
theorem key_inj {i : Q} {F : Mdl (gam Q)} (hF : Star i F) {m : F} (hme : op (ei i) • m = m) (k : Cm (Im i) (GM (JI i) F))
    (hk : ∀ w : Im i, op w.1 • m = F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) : ∃ q ∈ F.grading (-1), op (ei i) • q = q ∧ F.differential q = m := by
  have h1 : (k.1 (tI i)).1 ∈ F.grading (-2 + -1) := dgRightModuleCochains.map_mem k (tI_mem i)
  have h2 : op (ei i) • (k.1 (tI i)).1 = (k.1 (tI i)).1 := congrArg Subtype.val ((map_smul k.1 (op (ei i)) (tI i)).symm.trans (congrArg k.1 (tI_e i)))
  obtain ⟨q, p, hq, hqe, -, h3⟩ := UJ_rep (k.1 (tI i)).2 h1 h2
  rw [show (-2 + -1 + 2 : ℤ) = -1 by norm_num] at hq
  refine ⟨q, hq, hqe, ?_⟩
  have h4 := hk (tI i)
  have h5 : (k.1 ((Im i).differential (tI i))).1 = ∑ l, ∑ s : (i ⟶ l) ⊕ (l ⟶ i), op (db s) • (sg s • (k.1 (cI s)).1) := by
    refine (congrArg Subtype.val (map_tI_d k.1)).trans ?_
    refine (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun s _ => rfl)
  rw [h3, d_rep hq, h5] at h4
  have h6 := hF (F.differential q - m) (fun l s => F.differential (p l s) + (-1 : ℤ).negOnePow • sg s • op (db s.swap) • q + sg s • (k.1 (cI s)).1) (by
    simp only [smul_add, smul_sub, Finset.sum_add_distrib] at h4 ⊢
    rw [show op (tl i) • m = op (tI i).1 • m from rfl, h4]; abel)
  have h7 := h6.1
  rw [smul_sub, hme, ← F.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hqe] at h7
  exact sub_eq_zero.1 h7

section Ext0

variable (i : Q) {N : Type} [Zero N] (nc : ∀ j : Q, (j ⟶ i) ⊕ (i ⟶ j) → N)

open Classical in
/-- values on the double arrows into `i`, continued by 0 to all arrows -/
noncomputable def ext0 : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N
  | j, k, .double r => if h : k = i then nc j (h ▸ r) else 0
  | _, _, .loop _ => 0

theorem ext0_db (j : Q) (r : (j ⟶ i) ⊕ (i ⟶ j)) : ext0 i nc j i (GinzburgHom.double r) = nc j r := dite_eq_left rfl

theorem ext0_tl : ext0 i nc i i (GinzburgHom.loop i) = 0 := rfl

theorem ext0_mem {p : ∀ (j k : GinzburgQuiver Q), (j ⟶ k) → N → Prop} (h0 : ∀ j k e, p j k e 0) (h1 : ∀ j r, p j i (GinzburgHom.double r) (nc j r)) : ∀ j k e, p j k e (ext0 i nc j k e)
  | j, k, .double r => by
    by_cases h : k = i
    · subst h
      exact (ext0_db (Q := Q) k nc j r).symm ▸ h1 j r
    · have : ext0 i nc j k (GinzburgHom.double r) = 0 := dite_eq_right h
      rw [this]; exact h0 _ _ _
  | _, _, .loop _ => h0 _ _ _

end Ext0

/-- onto: each closed map `I_i → F J` is homotopic to `w ↦ m w` for a cocycle `m = m e_i` of degree 0 in `F` -/
theorem key_surj {i : Q} (hi : IsEmpty (i ⟶ i)) {F : Mdl (gam Q)} (hF : Star i F) (f : Cl (Im i) (GM (JI i) F)) :
    ∃ m ∈ F.grading 0, op (ei i) • m = m ∧ F.differential m = 0 ∧ ∃ k : Cm (Im i) (GM (JI i) F),
      ∀ w : Im i, (closedHom f w).1 = op w.1 • m + (F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) := by
  have h1 : (closedHom f (tI i)).1 ∈ F.grading (-2) := closedHom_mem f (tI_mem i)
  have h2 : op (ei i) • (closedHom f (tI i)).1 = (closedHom f (tI i)).1 := congrArg Subtype.val ((map_smul (closedHom f) (op (ei i)) (tI i)).symm.trans (congrArg (closedHom f) (tI_e i)))
  obtain ⟨m, n, hm, hme, hn, h3⟩ := UJ_rep (closedHom f (tI i)).2 h1 h2
  rw [show (-2 + 2 : ℤ) = 0 by norm_num] at hm
  have hne : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → k ≠ i := fun k s h => by
    subst h
    rcases s with a | a <;> exact hi.false a
  let nc : ∀ j : Q, (j ⟶ i) ⊕ (i ⟶ j) → GM (JI i) F := fun j r => sg r.swap • ⟨n j r.swap, ej_mem (hne j r.swap) F (hn j r.swap).2⟩
  have hnc : ∀ j k e, ext0 i nc j k e ∈ (GM (JI i) F).grading (ginzburgThreeDegree (Q := Q) e - 1) := by
    refine ext0_mem (Q := Q) i nc (p := fun j k e x => x ∈ (GM (JI i) F).grading (ginzburgThreeDegree (Q := Q) e - 1)) (fun _ _ _ => Submodule.zero_mem _) fun j r => ?_
    refine Submodule.smul_mem _ _ ?_
    show n j r.swap ∈ F.grading _
    have h4 := (hn j r.swap).1
    have h5 := dgs_swap r
    rwa [show (-2 - dgs r.swap : ℤ) = ginzburgThreeDegree (Q := Q) (GinzburgHom.double r) - 1 by rw [deg_db]; omega] at h4
  let k0 : Cm (Im i) (GM (JI i) F) := KI (ext0 i nc) hnc i
  have hk0 (x : Im i) : k0.1 x = Kf (ext0 i nc) x.1 := rfl
  have hk1 : k0.1 (tI i) = 0 := by
    have := Kf_arrow (ext0 i nc) (GinzburgHom.loop i) 1
    rw [mul_one, mul_one, ext0_tl, smul_zero] at this
    exact this
  have hk2 {l : Q} (s : (i ⟶ l) ⊕ (l ⟶ i)) : (k0.1 (cI s)).1 = sg s • n l s := by
    have h4 := Kf_arrow (ext0 i nc) (GinzburgHom.double s.swap) 1
    rw [mul_one, mul_one, ext0_db] at h4
    refine (congrArg Subtype.val ((hk0 (cI s)).trans h4)).trans ?_
    show op (ei l) • (sg s.swap.swap • n l s.swap.swap) = _
    rw [Sum.swap_swap, smul_comm, (hn l s).2]
  let B := closedHomotopyBoundary k0
  have hB (x : Im i) : closedHom B x = (GM (JI i) F).differential (k0.1 x) + k0.1 ((Im i).differential x) := closedHom_closedHomotopyBoundary_apply _ x
  let φ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] F := (UJ (JI i) F).subtype.comp (closedHom f - closedHom B)
  have hφ (x : Im i) : φ x = (closedHom f x).1 - (closedHom B x).1 := rfl
  have hφd (x : Im i) : F.differential (φ x) = φ ((Im i).differential x) := by
    rw [hφ, hφ, map_sub]
    exact congrArg₂ (· - ·) (congrArg Subtype.val (differential_closedHom f x)) (congrArg Subtype.val (differential_closedHom B x))
  have h5 : (k0.1 ((Im i).differential (tI i))).1 = ∑ l, ∑ s : (i ⟶ l) ⊕ (l ⟶ i), op (db s) • n l s := by
    refine (congrArg Subtype.val (map_tI_d k0.1)).trans ?_
    refine (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    refine (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    show op (db s) • (sg s • (k0.1 (cI s)).1) = _
    rw [hk2, smul_smul, sg_sq, one_smul]
  have h6 : φ (tI i) = op (tl i) • m := by
    rw [hφ, hB, hk1, map_zero, zero_add, h5, h3]; abel
  have h7 := hφd (tI i)
  rw [h6, map_tI_d φ, F.isCurvedDGRightModule.leibniz hm, act_dtl, Int.negOnePow_zero, one_smul] at h7
  have h8 := hF (F.differential m) (fun l s => sg s • (op (db s.swap) • m - φ (cI s))) (by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← add_sub_assoc, h7, sub_self])
  have hdm : F.differential m = 0 := by
    have := h8.1
    rwa [← F.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hme] at this
  have hφc {l : Q} (s : (i ⟶ l) ⊕ (l ⟶ i)) : φ (cI s) = op (db s.swap) • m := by
    have h9 := congrArg (sg s • ·) (h8.2 l s)
    simp only [smul_zero] at h9
    rw [smul_comm (sg s) (op (ei l)), smul_smul, sg_sq, one_smul, smul_sub, ← act_mul, db_r, ← map_smul, cI_e, sub_eq_zero] at h9
    exact h9.symm
  let μ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] F :=
    { toFun := fun x => op x.1 • m
      map_add' := fun x y => by
        show op (x.1 + y.1) • m = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • m = c • op x.1 • m
        rw [op_mul, op_unop, mul_smul] }
  have h10 (x : Im i) : φ x = op x.1 • m := by
    have := Im_ext (φ - μ) (by rw [LinearMap.sub_apply, h6]; exact sub_self _) (fun l s => by rw [LinearMap.sub_apply, hφc]; exact sub_self _) x
    rw [LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  refine ⟨m, hm, hme, hdm, k0, fun w => ?_⟩
  have h11 := h10 w
  rw [hφ, hB, sub_eq_iff_eq_add] at h11
  exact h11

end Key

end TWIST

end

section

namespace TWIST

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem Gc_Pc {i j : Q} {F : Mdl (gam Q)} {m : F} (hm : m ∈ F.grading 0) (hd : F.differential m = 0) (x : GM (JI i) (Pm j)) :
    (closedHom (Gc (JI i) (Pc j m hm hd)) x).1 = op x.1.1 • m := (Gc_apply _ _ x).trans (Pc_apply j m hm hd x.1)

/-- **(KEY)**, steps 2, 3 -/
theorem key : KEY Q := by
  intro i hi F hF j
  have hz : ∀ f : Hof (Pm j) ⟶ Hof F, (GI i).map f = 0 → f = 0 := by
    intro f h
    obtain ⟨g, rfl⟩ := rep f
    obtain ⟨m, hm, hd, hme, rfl⟩ := Pc_all j g
    obtain ⟨k, hk⟩ := (hm_zero_iff _).1 ((GF_map (JI i) (Pc j m hm hd)).symm.trans h)
    have hk' (x : GM (JI i) (Pm j)) : op x.1.1 • m = F.differential (k.1 x).1 + (k.1 ((GM (JI i) (Pm j)).differential x)).1 := (Gc_Pc hm hd x).symm.trans (congrArg Subtype.val (hk x))
    by_cases hj : j = i
    · subst hj
      obtain ⟨q, hq, -, hq'⟩ := key_inj hF hme (kpre (J1 j) k) fun w => by
        have h1 := hk' (closedHom (J1 j) w)
        rw [J1_apply, differential_closedHom] at h1
        exact h1
      exact Pc_zero j hm hd hq hq'
    · let e : GM (JI i) (Pm j) := ⟨eP j, UJ_Pm_ne hj _⟩
      have h1 := hk' e
      have h2 : (GM (JI i) (Pm j)).differential e = 0 := Subtype.ext (eP_d j)
      rw [h2, map_zero] at h1
      have h3 : (k.1 e).1 ∈ F.grading (0 + -1) := dgRightModuleCochains.map_mem k (show e ∈ (GM (JI i) (Pm j)).grading 0 from eP_mem j)
      exact Pc_zero j hm hd (by rwa [zero_add] at h3) ((add_zero _).symm.trans (h1.symm.trans hme))
  refine ⟨fun f g h => sub_eq_zero.1 (hz (f - g) (((GI i).map_sub).trans (sub_eq_zero.2 h))), fun g => ?_⟩
  obtain ⟨g, rfl⟩ := rep (M := GM (JI i) (Pm j)) (N := GM (JI i) F) g
  by_cases hj : j = i
  · subst hj
    obtain ⟨m, hm, hme, hd, k, hk⟩ := key_surj hi hF (J1 j ≫ g)
    refine ⟨Hm (Pc j m hm hd), (GF_map (JI j) _).trans ((quotient_map_eq_iff_exists_homotopy _ _).2 ⟨-kpre (J2 j) k, fun x => Subtype.ext ?_⟩)⟩
    have h1 := hk (closedHom (J2 j) x)
    have h2 : closedHom (J1 j) (closedHom (J2 j) x) = x := Subtype.ext (Subtype.ext ((J1_apply j _).trans (J2_apply j x)))
    have h3 : closedHom (J1 j ≫ g) (closedHom (J2 j) x) = closedHom g x := (LinearMap.congr_fun (closedHom_comp (J1 j) g) _).trans (congrArg (closedHom g) h2)
    rw [h3, J2_apply, differential_closedHom] at h1
    show (closedHom (Gc (JI j) (Pc j m hm hd)) x).1 - (closedHom g x).1 = F.differential (-(k.1 (closedHom (J2 j) x)).1) + -(k.1 (closedHom (J2 j) ((GM (JI j) (Pm j)).differential x))).1
    rw [Gc_Pc, h1, map_neg]; abel
  · let e : GM (JI i) (Pm j) := ⟨eP j, UJ_Pm_ne hj _⟩
    have h1 : (closedHom g e).1 ∈ F.grading 0 := closedHom_mem g (show e ∈ (GM (JI i) (Pm j)).grading 0 from eP_mem j)
    have h2 : (GM (JI i) (Pm j)).differential e = 0 := Subtype.ext (eP_d j)
    have h3' : (GM (JI i) F).differential (closedHom g e) = 0 := (differential_closedHom g e).trans (by rw [h2, map_zero])
    have h3 : F.differential (closedHom g e).1 = 0 := congrArg Subtype.val h3'
    refine ⟨Hm (Pc j _ h1 h3), (GF_map (JI i) _).trans (congrArg Hm (closedHom_ext fun x => Subtype.ext ?_))⟩
    rw [Gc_Pc]
    have h4 : op x.1.1 • e = x := Subtype.ext (eP_act j x.1)
    exact congrArg Subtype.val ((map_smul (closedHom g) (op x.1.1) e).symm.trans (congrArg (closedHom g) h4))

/-- **KEY, the text of the interface**: no loop at `i`; `G` is bijective on the maps from `P_j` to the shifts of `S_k` -/
theorem keys : KEYS Q := fun i hi j k n => key i hi ((Sm k).shift n) (star_shift (step4 i k).2.2.1 n) j

end Key

end TWIST

end
