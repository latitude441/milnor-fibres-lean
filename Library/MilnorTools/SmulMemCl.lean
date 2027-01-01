/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegOfRay
public import Library.MilnorTools.FixIffOnFace

@[expose] public section

/-!
# Real solutions on the closed chamber are determined by their values at the edges

HAND PROOF. Let `a_j` be the walls of the chamber, `o_j` the dual basis (the edges), and `b_i` the positive roots, which are a tight frame: `∑ (b_i, v) b_i = T v`. A flat pair is a function `p` with the gradient `w` on the open chamber, with `dw(ξ) = μ ∑ (b_i, w)(b_i, ξ)/(b_i, x) b_i` and `(w, x) = κ p`, `κ = 1 + μ T`; `p` is continuous on the closed chamber.
(1) `Flat.w_exp`, `Flat.p_exp`: `w` and `p` are homogeneous of the degrees `μ T` and `κ`. `Sys.mono`: `|w|` does not decrease in the directions of the closed chamber, because the derivative of `|w|²` is a sum of nonnegative terms. So `w` is bounded on bounded sets (`Sys.bdd`), and a solution on the open chamber extends to the closed one (`ext_flat`).
(2) `Flat.no_max`: let `μ T > 1`. Then `p` has no positive maximum on the part of a sphere in the open chamber. At a maximum `z` the gradient is `c z` with `c > 0` (`Flat.radial`). The second derivative of `p` along a circle through `z` is a positive multiple of `μ T - 1`, so it is positive.
(3) Facets. The part of `w` normal to a wall satisfies along the edge direction an equation with a singular term `θ/r`, `θ > 0`, so it tends to 0 at the open facet (`Flat.normal`, `decay`). So `w` has a limit there, tangent to the facet (`Flat.lim`). The restriction of `p` to a facet is a flat pair for the projected roots, with the same `μ`, `κ`, `T` (`Fr.facet`, `Flat.facet`).
(4) `edge_neg`: if `p ≤ 0` at all edges, then `p ≤ 0`. Use induction on the number of walls. By (3) `p ≤ 0` on each facet. If `p` is positive at an interior point, it has a positive maximum on a sphere in the open chamber, against (2). In dimension 1 use that `p` is homogeneous.
(5) So two solutions with the same values at the edges are equal (`edge_uniq`). `edge_zero`, `edge_three`: the solution that is 1 at `o_j` and 0 at the other edges is 0 on the wall `j` and positive elsewhere, and each solution that is 0 on this wall is a multiple of it.
(6) For a Coxeter group, `trace_one` gives `T = h/2`, and `h/2 > 1` in rank at least 2 (`order_gt`). The model `Psi` changes the reflection form into the standard scalar product, and `bridge` says that the real part of a complex solution is a real solution. `two_e`: if solutions exist with each gradient at one point, the values at the edges can be prescribed, because the map from the solutions to these values is injective between spaces of the same dimension. `unitProof_EDGE` collects these statements.

FIDELITY. This is a support file. It states no printed result of the paper. The existence of a solution with prescribed values has the hypothesis `SolEx` in its statement.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open Topology Filter

namespace OBEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The linear form `x ↦ (u, x)` on the real space `V`; `x` has its coordinates in the basis of the simple roots, and `( , )` is the reflection form (the roots have length 1). It is the real form of `CLFOLDOPP.pr`. -/
noncomputable def prR (M : CoxeterMatrix B) (u : B →₀ ℝ) : (B → ℝ) →L[ℝ] ℝ :=
  ∑ i, F16.CoxeterMatrix.geometricForm M u (simpleRoot i) • ContinuousLinearMap.proj i

/-- The open chamber `C`: `(α_j, x) > 0` for each simple root `α_j`. -/
def oCh (M : CoxeterMatrix B) : Set (B → ℝ) := {x | ∀ j, 0 < prR M (simpleRoot j) x}

/-- The closed chamber: `(α_j, x) ≥ 0` for each simple root `α_j`. -/
def cCh (M : CoxeterMatrix B) : Set (B → ℝ) := {x | ∀ j, 0 ≤ prR M (simpleRoot j) x}

/-- A real point as a point of `V_ℂ`. -/
noncomputable def re2c (x : B → ℝ) : B → ℂ := fun i => (x i : ℂ)

/-- `p` is a REAL SOLUTION on the chamber: `p` is continuous on the closed chamber, and on the open chamber it is two times differentiable, `d_ξ d_η p = ∑_u ((u, ξ) (u, η) / (u, x)) d_u p`
(sum over the positive roots `u`, of length 1) and `d_x p = ((h + 2) / 2) p`. These are the two equations of `CLFOLDOPP.IsSol` on real points. The values of `p` outside the closed chamber have no role. -/
structure IsRSol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : (B → ℝ) → ℝ) : Prop where
  cont : ContinuousOn p (cCh M)
  diff : ∀ x ∈ oCh M, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (fderiv ℝ p) x
  sys : ∀ x ∈ oCh M, ∀ ξ η, fderiv ℝ (fun w => fderiv ℝ p w η) x ξ =
    ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then prR M u.1 ξ * prR M u.1 η / prR M u.1 x * fderiv ℝ p x u.1 else 0
  euler : ∀ x ∈ oCh M, fderiv ℝ p x x = (((χ.order : ℝ) + 2) / 2) * p x

def SolEx (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∃ x₀ ∈ oCh M, ∀ l : (B → ℂ) →L[ℂ] ℂ, ∃ f : (B → ℂ) → ℂ, (∀ z : B → ℂ, (∀ j, 0 < (pr M (simpleRoot j) z).re) → IsSol cs χ f z) ∧ fderiv ℂ f (re2c x₀) = l

end Def

/-- **EDGE with TRACE.** `W` finite irreducible, `h` its Coxeter number, `ω_i` the dual basis of the simple roots (the edges of the chamber). -/
def UNIT_EDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
  (∀ v : B →₀ ℝ, ∑ u : Lbl cs, (open Classical in if IsNonneg u.1 then F16.CoxeterMatrix.geometricForm M u.1 v • u.1 else 0) = ((χ.order : ℝ) / 2) • v) ∧
  (∀ (Y : Submodule ℝ (B →₀ ℝ)) (P : (B →₀ ℝ) → (B →₀ ℝ)), (∀ v, P v ∈ Y ∧ ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M (P v) y = F16.CoxeterMatrix.geometricForm M v y) →
    ∑ u : Lbl cs, (open Classical in if IsNonneg u.1 then F16.CoxeterMatrix.geometricForm M (P u.1) (P u.1) else 0) = (χ.order : ℝ) * Module.finrank ℝ Y / 2) ∧
  (∀ f : (B → ℂ) → ℂ, (∀ x ∈ oCh M, IsSol cs χ f (re2c x)) → ∃ p, IsRSol cs χ p ∧ ∀ x ∈ oCh M, p x = (f (re2c x)).re) ∧
  (∀ p q, IsRSol cs χ p → IsRSol cs χ q → ∀ c d : ℝ, IsRSol cs χ fun x => c * p x + d * q x) ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
  (∀ p, IsRSol cs χ p → (∀ i, p (ω i) ≤ 0) → ∀ x ∈ cCh M, p x ≤ 0) ∧
  (∀ p q, IsRSol cs χ p → IsRSol cs χ q → (∀ i, p (ω i) = q (ω i)) → ∀ x ∈ cCh M, p x = q x) ∧
  (SolEx cs χ → ∀ c : B → ℝ, ∃ p, IsRSol cs χ p ∧ ∀ i, p (ω i) = c i) ∧
  ∀ (j : B) (p : (B → ℝ) → ℝ), IsRSol cs χ p → (∀ i, p (ω i) = if i = j then 1 else 0) →
    (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → p x = 0) ∧ (∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < p x) ∧
    ∀ q, IsRSol cs χ q → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q x = 0) → ∀ x ∈ cCh M, q x = q (ω j) * p x

end OBEDGE

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE.Abs

section Basic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [Fintype ι]

/-- the open chamber of the vectors `a j` -/
def Ch (a : J → E) : Set E := {x | ∀ j, 0 < ⟪a j, x⟫}

/-- the closed chamber -/
def Cl (a : J → E) : Set E := {x | ∀ j, 0 ≤ ⟪a j, x⟫}

/-- chamber data: walls `a j`, edges `o j` (the dual basis), a finite family `b i` of nonnegative combinations of the walls that is a tight frame with the constant `T` -/
structure Fr (a o : J → E) (b : ι → E) (T : ℝ) : Prop where
  dual : ∀ j k, j ≠ k → ⟪a j, o k⟫ = 0
  one : ∀ j, ⟪a j, o j⟫ = 1
  exp : ∀ x, ∑ j, ⟪a j, x⟫ • o j = x
  nonneg : ∀ i j, 0 ≤ ⟪b i, o j⟫
  simple : ∀ j, ∃ i, b i = a j
  tight : ∀ v, ∑ i, ⟪b i, v⟫ • b i = T • v

/-- the right side of the system: `ξ ↦ μ ∑ (b, ξ) (b, v) / (b, x) b` -/
noncomputable def Om (b : ι → E) (μ : ℝ) (x v : E) : E →L[ℝ] E :=
  ∑ i, (μ * (⟪b i, v⟫ / ⟪b i, x⟫)) • (innerSL ℝ (b i)).smulRight (b i)

theorem Om_apply (b : ι → E) (μ : ℝ) (x v ξ : E) : Om b μ x v ξ = ∑ i, (μ * (⟪b i, v⟫ / ⟪b i, x⟫) * ⟪b i, ξ⟫) • b i := by
  simp only [Om, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- the system on the open chamber -/
def Sys (a : J → E) (b : ι → E) (μ : ℝ) (w : E → E) : Prop := ∀ x ∈ Ch a, HasFDerivAt w (Om b μ x (w x)) x

/-- a flat pair on the open chamber: `w` is the gradient of `p`, `w` solves the system, `(w, x) = κ p`; `p` is continuous on the closed chamber -/
structure Flat (a : J → E) (b : ι → E) (μ κ : ℝ) (p : E → ℝ) (w : E → E) : Prop where
  cont : ContinuousOn p (Cl a)
  grad : ∀ x ∈ Ch a, HasFDerivAt p (innerSL ℝ (w x)) x
  sys : ∀ x ∈ Ch a, HasFDerivAt w (Om b μ x (w x)) x
  euler : ∀ x ∈ Ch a, ⟪w x, x⟫ = κ * p x

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}

theorem Ch_sub : Ch a ⊆ Cl a := fun _ h j => (h j).le

theorem isOpen_Ch : IsOpen (Ch a) := by
  have : Ch a = ⋂ j, {x | 0 < ⟪a j, x⟫} := by ext; simp [Ch]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem isClosed_Cl : IsClosed (Cl a) := by
  have : Cl a = ⋂ j, {x | 0 ≤ ⟪a j, x⟫} := by ext; simp [Cl]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_const.inner continuous_id)

theorem convex_Ch : Convex ℝ (Ch a) := by
  intro x hx y hy s t hs ht hst j
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using hy j
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx j)) (mul_nonneg ht (hy j).le)

theorem add_mem_Ch {x y : E} (hx : x ∈ Ch a) (hy : y ∈ Cl a) : x + y ∈ Ch a := fun j => by
  rw [inner_add_right]; exact add_pos_of_pos_of_nonneg (hx j) (hy j)

theorem smul_mem_Cl {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : x ∈ Cl a) : t • x ∈ Cl a := fun j => by
  rw [inner_smul_right]; exact mul_nonneg ht (hx j)

theorem smul_mem_Ch {x : E} {t : ℝ} (ht : 0 < t) (hx : x ∈ Ch a) : t • x ∈ Ch a := fun j => by
  rw [inner_smul_right]; exact mul_pos ht (hx j)

/-- the sum of the edges -/
noncomputable def ctr (o : J → E) : E := ∑ j, o j

namespace Fr

variable (F : Fr a o b T)

include F

theorem inner_ctr (j : J) : ⟪a j, ctr o⟫ = 1 := by
  classical
  rw [ctr, inner_sum, Finset.sum_eq_single j (fun k _ h => F.dual j k (Ne.symm h)) (fun h => absurd (Finset.mem_univ j) h), F.one]

theorem ctr_mem : ctr o ∈ Ch a := fun j => by rw [F.inner_ctr]; exact one_pos

theorem edge_mem (j : J) : o j ∈ Cl a := fun k => by
  by_cases h : k = j
  · subst h; rw [F.one]; exact zero_le_one
  · rw [F.dual k j h]

theorem closure_Ch : closure (Ch a) = Cl a := by
  refine Set.Subset.antisymm (closure_minimal Ch_sub isClosed_Cl) fun x hx => ?_
  have h1 : Tendsto (fun t : ℝ => x + t • ctr o) (𝓝[>] 0) (𝓝 x) := by
    have h2 : Continuous fun t : ℝ => x + t • ctr o := by fun_prop
    have h3 := h2.tendsto 0
    rw [zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [add_comm]
  exact add_mem_Ch (smul_mem_Ch ht F.ctr_mem) hx

/-- the coordinates of a frame vector -/
theorem inner_b (v x : E) : ⟪v, x⟫ = ∑ j, ⟪a j, x⟫ * ⟪v, o j⟫ := by
  conv_lhs => rw [← F.exp x]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]

theorem b_nonneg (i : ι) {x : E} (hx : x ∈ Cl a) : 0 ≤ ⟪b i, x⟫ := by
  rw [F.inner_b]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (F.nonneg i j)

theorem b_pos {i : ι} (hi : b i ≠ 0) {x : E} (hx : x ∈ Ch a) : 0 < ⟪b i, x⟫ := by
  refine lt_of_le_of_ne (F.b_nonneg i (Ch_sub hx)) fun h => hi ?_
  rw [F.inner_b, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hx j).le (F.nonneg i j)] at h
  have h1 : ∀ j, ⟪b i, o j⟫ = 0 := fun j => (mul_eq_zero.1 (h j (Finset.mem_univ j))).resolve_left (hx j).ne'
  have h2 : ⟪b i, b i⟫ = 0 := by rw [F.inner_b]; exact Finset.sum_eq_zero fun j _ => by rw [h1, mul_zero]
  exact inner_self_eq_zero.1 h2

theorem sq_sum (v : E) : ∑ i, ⟪b i, v⟫ * ⟪b i, v⟫ = T * ⟪v, v⟫ := by
  have h := congrArg (fun y => ⟪y, v⟫) (F.tight v)
  simp only [sum_inner, real_inner_smul_left] at h
  exact h

end Fr

/-- the system along the radius: `Ω(x) w x = μ T w` -/
theorem Om_self (F : Fr a o b T) {x : E} (hx : x ∈ Ch a) (v : E) : Om b μ x v x = (μ * T) • v := by
  rw [Om_apply, mul_smul, ← F.tight v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : b i = 0
  · simp [hi]
  · rw [smul_smul, mul_assoc, div_mul_cancel₀ _ (F.b_pos hi hx).ne']

theorem Om_lin (b : ι → E) (μ : ℝ) (x v v' : E) (c d : ℝ) : Om b μ x (c • v + d • v') = c • Om b μ x v + d • Om b μ x v' := by
  simp only [Om, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, ← add_smul, inner_add_right, inner_smul_right, inner_smul_right]
  congr 1
  ring

/-- flat pairs form a vector space -/
theorem Flat.comb {q : E → ℝ} {v : E → E} (H : Flat a b μ κ p w) (H' : Flat a b μ κ q v) (c d : ℝ) :
    Flat a b μ κ (fun x => c * p x + d * q x) (fun x => c • w x + d • v x) where
  cont := (H.cont.const_mul c).add (H'.cont.const_mul d)
  grad x hx := by
    have h := ((H.grad x hx).const_mul c).add ((H'.grad x hx).const_mul d)
    convert h using 1
    rw [map_add, map_smul, map_smul]
  sys x hx := by
    have h := ((H.sys x hx).const_smul c).add ((H'.sys x hx).const_smul d)
    rw [Om_lin]
    exact h
  euler x hx := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, H.euler x hx, H'.euler x hx]; ring

/-- `w` is homogeneous of degree `μ T` along the rays -/
theorem Flat.w_exp (F : Fr a o b T) (H : Flat a b μ κ p w) {x : E} (hx : x ∈ Ch a) (t : ℝ) :
    w (Real.exp t • x) = Real.exp (μ * T * t) • w x := by
  let f : ℝ → E := fun t => Real.exp (-(μ * T * t)) • w (Real.exp t • x)
  have hd : ∀ t, HasDerivAt f 0 t := fun t => by
    have hy : Real.exp t • x ∈ Ch a := smul_mem_Ch (Real.exp_pos t) hx
    have h1 : HasDerivAt (fun t : ℝ => Real.exp t • x) (Real.exp t • x) t := (Real.hasDerivAt_exp t).smul_const x
    have h2 : HasDerivAt (fun t : ℝ => w (Real.exp t • x)) ((μ * T) • w (Real.exp t • x)) t := by
      have h := (H.sys _ hy).comp_hasDerivAt t h1
      rw [Om_self F hy] at h
      exact h
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-(μ * T * t))) (Real.exp (-(μ * T * t)) * (-(μ * T * 1))) t :=
      (((hasDerivAt_id t).const_mul (μ * T)).neg).exp
    have h4 := h3.smul h2
    convert h4 using 1
    rw [smul_smul, ← add_smul]
    have : Real.exp (-(μ * T * t)) * (μ * T) + Real.exp (-(μ * T * t)) * -(μ * T * 1) = 0 := by ring
    rw [this, zero_smul]
  have h0 : f t = f 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h1 : f 0 = w x := by simp [f]
  rw [h1] at h0
  rw [← h0]
  simp only [f]
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem Flat.p_exp (F : Fr a o b T) (H : Flat a b μ κ p w) (hκ : κ = 1 + μ * T) (h0 : κ ≠ 0) {x : E} (hx : x ∈ Ch a) (t : ℝ) :
    p (Real.exp t • x) = Real.exp (κ * t) * p x := by
  have h1 := H.euler _ (smul_mem_Ch (Real.exp_pos t) hx)
  rw [H.w_exp F hx, real_inner_smul_left, inner_smul_right, H.euler x hx] at h1
  apply mul_left_cancel₀ h0
  have h2 : Real.exp (κ * t) = Real.exp t * Real.exp (μ * T * t) := by rw [← Real.exp_add, hκ]; congr 1; ring
  rw [← h1, h2]; ring

/-- the length of `w` does not decrease along the directions of the closed chamber -/
theorem Sys.mono (F : Fr a o b T) (H : Sys a b μ w) (hμ : 0 ≤ μ) {x v : E} (hx : x ∈ Ch a) (hv : v ∈ Cl a) : ‖w x‖ ≤ ‖w (x + v)‖ := by
  let g : ℝ → ℝ := fun t => ⟪w (x + t • v), w (x + t • v)⟫
  have hm : ∀ t : ℝ, 0 ≤ t → x + t • v ∈ Ch a := fun t ht => add_mem_Ch hx (smul_mem_Cl ht hv)
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (⟪w (x + t • v), Om b μ (x + t • v) (w (x + t • v)) v⟫ + ⟪Om b μ (x + t • v) (w (x + t • v)) v, w (x + t • v)⟫) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      have h := ((hasDerivAt_id t).smul_const v).const_add x
      rw [one_smul] at h; exact h
    have h2 := (H _ (hm t ht)).comp_hasDerivAt t h1
    exact h2.inner ℝ h2
  have hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ ⟪w (x + t • v), Om b μ (x + t • v) (w (x + t • v)) v⟫ := fun t ht => by
    rw [Om_apply, inner_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [inner_smul_right, real_inner_comm (b i) (w (x + t • v))]
    have h1 := F.b_nonneg i (Ch_sub (hm t ht))
    have h2 := F.b_nonneg i hv
    have h3 : μ * (⟪b i, w (x + t • v)⟫ / ⟪b i, x + t • v⟫) * ⟪b i, v⟫ * ⟪b i, w (x + t • v)⟫ = μ * (⟪b i, w (x + t • v)⟫ * ⟪b i, w (x + t • v)⟫ / ⟪b i, x + t • v⟫) * ⟪b i, v⟫ := by ring
    rw [h3]
    exact mul_nonneg (mul_nonneg hμ (div_nonneg (mul_self_nonneg _) h1)) h2
  have hmo : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht; exact (hd t ht.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hd t ht.1.le).deriv]
      have h1 := hn t ht.1.le
      have h2 := h1
      rw [real_inner_comm] at h2
      exact add_nonneg h1 h2
  have h1 := hmo (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, zero_smul, add_zero, one_smul, real_inner_self_eq_norm_sq] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem Sys.w_cont (H : Sys a b μ w) : ContinuousOn w (Ch a) := fun x hx => (H x hx).continuousAt.continuousWithinAt

/-- the gradient is bounded on bounded parts of the open chamber -/
theorem Sys.bdd [FiniteDimensional ℝ E] (F : Fr a o b T) (H : Sys a b μ w) (hμ : 0 ≤ μ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ch a, ‖x‖ ≤ R → ‖w x‖ ≤ K := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  let S : Set E := Metric.closedBall 0 (R + ‖ctr o‖) ∩ {y | ∀ j, 1 ≤ ⟪a j, y⟫}
  have hS : IsCompact S := by
    refine (isCompact_closedBall _ _).inter_right ?_
    have : {y : E | ∀ j, 1 ≤ ⟪a j, y⟫} = ⋂ j, {y | 1 ≤ ⟪a j, y⟫} := by ext; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hS2 : S ⊆ Ch a := fun y hy j => lt_of_lt_of_le one_pos (hy.2 j)
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn (H.w_cont.mono hS2)
  refine ⟨max K 0, le_max_right _ _, fun x hx hR => ((H.mono F hμ hx (Ch_sub F.ctr_mem)).trans (hK _ ⟨?_, fun j => ?_⟩)).trans (le_max_left _ _)⟩
  · rw [mem_closedBall_zero_iff]; exact (norm_add_le _ _).trans (by linarith)
  · rw [inner_add_right, F.inner_ctr]; linarith [hx j]

theorem Flat.mono (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 ≤ μ) {x v : E} (hx : x ∈ Ch a) (hv : v ∈ Cl a) : ‖w x‖ ≤ ‖w (x + v)‖ := Sys.mono F H.sys hμ hx hv

theorem Flat.bdd [FiniteDimensional ℝ E] (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 ≤ μ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ch a, ‖x‖ ≤ R → ‖w x‖ ≤ K := Sys.bdd F H.sys hμ R

theorem ext_flat [FiniteDimensional ℝ E] (F : Fr a o b T) (hμ : 0 ≤ μ) {p₀ : E → ℝ} (hg : ∀ x ∈ Ch a, HasFDerivAt p₀ (innerSL ℝ (w x)) x) (hs : Sys a b μ w)
    (he : ∀ x ∈ Ch a, ⟪w x, x⟫ = κ * p₀ x) : ∃ p, Flat a b μ κ p w ∧ ∀ x ∈ Ch a, p x = p₀ x := by
  have hcl : ∀ {x}, x ∈ Cl a → x ∈ closure (Ch a) := fun {x} hx => by rw [F.closure_Ch]; exact hx
  have h1 : ∀ x ∈ Ch a, extendFrom (Ch a) p₀ x = p₀ x := fun x hx => extendFrom_eq (hcl (Ch_sub hx)) ((hg x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : ∀ x ∈ Cl a, ∃ y, Tendsto p₀ (𝓝[Ch a] x) (𝓝 y) := fun x hx => by
    obtain ⟨K, hK0, hK⟩ := Sys.bdd F hs hμ (‖x‖ + 1)
    have hL : LipschitzOnWith (Real.toNNReal K) p₀ (Ch a ∩ Metric.ball x 1) := by
      refine (convex_Ch.inter (convex_ball x 1)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f' := fun y => innerSL ℝ (w y)) (fun y hy => (hg y hy.1).hasFDerivWithinAt) fun y hy => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK0, innerSL_apply_norm]
      refine hK y hy.1 ?_
      have h4 : ‖y - x‖ < 1 := mem_ball_iff_norm.1 hy.2
      have h5 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      linarith
    obtain ⟨g, hgL, hgs⟩ := hL.extend_real
    refine ⟨g x, ((hgL.continuous.tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x one_pos)] with y h3 h4 using (hgs ⟨h3, h4⟩).symm
  refine ⟨extendFrom (Ch a) p₀, ⟨continuousOn_extendFrom (fun x hx => hcl hx) h2, fun x hx => (hg x hx).congr_of_eventuallyEq ?_, hs, fun x hx => by rw [h1 x hx]; exact he x hx⟩, h1⟩
  filter_upwards [isOpen_Ch.mem_nhds hx] with y hy using h1 y hy

/-- a flat pair with `w z = 0` at one point is `0` -/
theorem Flat.zero (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 ≤ μ) {z : E} (hz : z ∈ Ch a) (h0 : w z = 0) {x : E} (hx : x ∈ Ch a) : w x = 0 := by
  have h1 : ∃ t : ℝ, Real.exp t • z - x ∈ Cl a := by
    let c : ℝ := ∑ j, ⟪a j, x⟫ / ⟪a j, z⟫ + 1
    have hc0 : ∀ j, 0 ≤ ⟪a j, x⟫ / ⟪a j, z⟫ := fun j => div_nonneg (hx j).le (hz j).le
    have hc : 0 < c := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hc0 j) one_pos
    refine ⟨Real.log c, fun j => ?_⟩
    rw [Real.exp_log hc, inner_sub_right, inner_smul_right, sub_nonneg]
    have h2 : ⟪a j, x⟫ / ⟪a j, z⟫ ≤ c := (Finset.single_le_sum (f := fun j => ⟪a j, x⟫ / ⟪a j, z⟫) (fun j _ => hc0 j) (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
    exact (div_le_iff₀ (hz j)).1 h2
  obtain ⟨t, ht⟩ := h1
  have h2 := H.mono F hμ hx ht
  rw [add_sub_cancel, H.w_exp F hz, h0, smul_zero, norm_zero] at h2
  exact norm_le_zero_iff.1 h2

end Basic

end OBEDGE.Abs

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE.Abs

section Max

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}

/-- the circle through `z` in the direction `η` -/
noncomputable def cir (z η : E) (t : ℝ) : E := Real.cos t • z + Real.sin t • η

theorem cir_zero (z η : E) : cir z η 0 = z := by simp [cir]

theorem cir_d (z η : E) (t : ℝ) : HasDerivAt (cir z η) (cir η (-z) t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const z).add ((Real.hasDerivAt_sin t).smul_const η)
  have e : cir η (-z) t = -Real.sin t • z + Real.cos t • η := by simp only [cir, smul_neg, neg_smul]; abel
  rw [e]
  exact h

theorem cir_norm {z η : E} (h : ⟪z, η⟫ = 0) (hn : ‖η‖ = ‖z‖) (t : ℝ) : ‖cir z η t‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h2 : ⟪η, η⟫ = ⟪z, z⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn]
  have h3 : ⟪η, z⟫ = 0 := by rw [real_inner_comm]; exact h
  simp only [cir, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, h, h2, h3]
  linear_combination ⟪z, z⟫ * Real.sin_sq_add_cos_sq t

/-- at a maximum of `p` on the part of a sphere in the open chamber the gradient is radial -/
theorem Flat.crit (H : Flat a b μ κ p w) {z : E} (hz : z ∈ Ch a) (hmax : ∀ x ∈ Ch a, ‖x‖ = ‖z‖ → p x ≤ p z) {η : E} (hη : ⟪z, η⟫ = 0) (hn : ‖η‖ = ‖z‖) :
    IsLocalMax (fun t => p (cir z η t)) 0 ∧ ⟪w z, η⟫ = 0 := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), cir z η t ∈ Ch a := (cir_d z η 0).continuousAt.eventually (isOpen_Ch.mem_nhds (by rw [cir_zero]; exact hz))
  have h1 : IsLocalMax (fun t => p (cir z η t)) 0 := by
    filter_upwards [hc] with t ht
    rw [cir_zero]
    exact hmax _ ht (cir_norm hη hn t)
  have h2 : HasDerivAt (fun t => p (cir z η t)) (⟪w z, η⟫) 0 := by
    have h3 := (H.grad (cir z η 0) (by rw [cir_zero]; exact hz)).comp_hasDerivAt 0 (cir_d z η 0)
    rw [cir_zero, cir_zero] at h3
    exact h3
  exact ⟨h1, h1.hasDerivAt_eq_zero h2⟩

theorem Flat.radial (H : Flat a b μ κ p w) {z : E} (hz : z ∈ Ch a) (hz0 : z ≠ 0) (hmax : ∀ x ∈ Ch a, ‖x‖ = ‖z‖ → p x ≤ p z) : w z = (κ * p z / ⟪z, z⟫) • z := by
  have hzz : ⟪z, z⟫ ≠ 0 := inner_self_ne_zero.2 hz0
  have h1 : ∀ η, ⟪z, η⟫ = 0 → ⟪w z, η⟫ = 0 := fun η hη => by
    by_cases h0 : η = 0
    · rw [h0, inner_zero_right]
    · have hn : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
      have h2 := (H.crit hz hmax (η := (‖z‖ / ‖η‖) • η) (by rw [inner_smul_right, hη, mul_zero])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hn])).2
      rw [inner_smul_right] at h2
      exact (mul_eq_zero.1 h2).resolve_left (div_ne_zero hnz hn)
  set d := w z - (κ * p z / ⟪z, z⟫) • z with hd
  have h2 : ⟪z, d⟫ = 0 := by
    rw [hd, inner_sub_right, inner_smul_right, real_inner_comm, H.euler z hz, div_mul_cancel₀ _ hzz, sub_self]
  have h3 : ⟪d, d⟫ = 0 := by
    nth_rewrite 1 [hd]
    rw [inner_sub_left, real_inner_smul_left, h1 d h2, h2, mul_zero, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- **no positive maximum on a sphere inside the open chamber** (`μ T > 1`, dimension at least 2) -/
theorem Flat.no_max (F : Fr a o b T) (H : Flat a b μ κ p w) (hκ : 0 < κ) (hT : 1 < μ * T) {z ξ : E} (hz : z ∈ Ch a) (hz0 : z ≠ 0) (hξ0 : ξ ≠ 0) (hξ : ⟪z, ξ⟫ = 0)
    (hp : 0 < p z) (hmax : ∀ x ∈ Ch a, ‖x‖ = ‖z‖ → p x ≤ p z) : False := by
  have hzz : 0 < ⟪z, z⟫ := real_inner_self_pos.2 hz0
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ0
  set η := (‖z‖ / ‖ξ‖) • ξ with hηd
  have hη : ⟪z, η⟫ = 0 := by rw [hηd, inner_smul_right, hξ, mul_zero]
  have hηn : ‖η‖ = ‖z‖ := by rw [hηd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hn]
  obtain ⟨hloc, hw0⟩ := H.crit hz hmax hη hηn
  have hrad := H.radial hz hz0 hmax
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), cir z η t ∈ Ch a := (cir_d z η 0).continuousAt.eventually (isOpen_Ch.mem_nhds (by rw [cir_zero]; exact hz))
  let ψ : ℝ → ℝ := fun t => ⟪w (cir z η t), cir η (-z) t⟫
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => p (cir z η t)) (ψ t) t := by
    filter_upwards [hc] with t ht
    exact (H.grad _ ht).comp_hasDerivAt t (cir_d z η t)
  have h2 : deriv (fun t => p (cir z η t)) =ᶠ[𝓝 0] ψ := h1.mono fun t ht => ht.deriv
  have h3 : HasDerivAt ψ (⟪w z, -z⟫ + ⟪Om b μ z (w z) η, η⟫) 0 := by
    have e1 := (H.sys (cir z η 0) (by rw [cir_zero]; exact hz)).comp_hasDerivAt 0 (cir_d z η 0)
    have e2 := cir_d η (-z) 0
    have e3 := e1.inner ℝ e2
    simp only [cir_zero, Function.comp_apply] at e3
    exact e3
  have h4 : ⟪w z, -z⟫ + ⟪Om b μ z (w z) η, η⟫ = κ * p z * (μ * T - 1) := by
    have e1 : ⟪Om b μ z (w z) η, η⟫ = μ * (κ * p z / ⟪z, z⟫) * (T * ⟪η, η⟫) := by
      rw [Om_apply, sum_inner, ← F.sq_sum η, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : b i = 0
      · simp [hi]
      · rw [real_inner_smul_left, hrad, inner_smul_right, mul_div_assoc, div_self (F.b_pos hi hz).ne', mul_one]; ring
    have e2 : ⟪η, η⟫ = ⟪z, z⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hηn]
    rw [e1, e2, inner_neg_right, H.euler z hz]
    field_simp
    ring
  have h5 : 0 < κ * p z * (μ * T - 1) := mul_pos (mul_pos hκ hp) (sub_pos.2 hT)
  have h6 : deriv (deriv fun t => p (cir z η t)) 0 = κ * p z * (μ * T - 1) := by rw [h2.deriv_eq, h3.deriv, h4]
  have h7 : IsLocalMin (fun t => p (cir z η t)) 0 := isLocalMin_of_deriv_deriv_pos (by rw [h6]; exact h5) hloc.deriv_eq_zero h1.self_of_nhds.continuousAt
  have h8 : (fun t => p (cir z η t)) =ᶠ[𝓝 0] fun _ => p (cir z η 0) := by
    filter_upwards [hloc, h7] with t e1 e2 using le_antisymm e1 e2
  have h9 : deriv (fun t => p (cir z η t)) =ᶠ[𝓝 0] fun _ => 0 := h8.eventually_nhds.mono fun t ht => by
    have ht' : (fun t => p (cir z η t)) =ᶠ[𝓝 t] fun _ => p (cir z η 0) := ht
    rw [ht'.deriv_eq, deriv_const]
  rw [h9.deriv_eq, deriv_const] at h6
  exact h5.ne h6

end Max

/-- the normal part tends to `0`: `N' = -θ N + q` with `|q| ≤ Q e^(-t)` on `t ≥ 0` -/
theorem decay {θ s M Q : ℝ} (hs : 0 < s) (hsθ : s ≤ θ) (hs4 : s ≤ 1 / 4) (hM : 0 ≤ M) (hQ : 0 ≤ Q) {N N' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt N (N' t) t)
    (hN : ∀ t, 0 ≤ t → |N t| ≤ M) (hq : ∀ t, 0 ≤ t → |N' t + θ * N t| ≤ Q * Real.exp (-t)) {t : ℝ} (ht : 0 ≤ t) :
    N t ^ 2 ≤ Real.exp (-(2 * s * t)) * (M ^ 2 + 4 * M * Q) := by
  let ψ : ℝ → ℝ := fun t => Real.exp (2 * s * t) * N t ^ 2 + 4 * M * Q * Real.exp (-(1 / 2 * t))
  have h1 : ∀ t, 0 ≤ t → HasDerivAt ψ (Real.exp (2 * s * t) * (2 * s) * N t ^ 2 + Real.exp (2 * s * t) * (2 * N t * N' t) + 4 * M * Q * (Real.exp (-(1 / 2 * t)) * (-(1 / 2)))) t := fun t ht => by
    have e1 : HasDerivAt (fun t : ℝ => Real.exp (2 * s * t)) (Real.exp (2 * s * t) * (2 * s)) t := by
      have h := ((hasDerivAt_id t).const_mul (2 * s)).exp
      simpa using h
    have e2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 * t))) (Real.exp (-(1 / 2 * t)) * (-(1 / 2))) t := by
      have h := (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).neg).exp
      simpa using h
    have e3 : HasDerivAt (fun t => N t ^ 2) (2 * N t * N' t) t := by
      have h := (hd t ht).fun_pow 2
      simpa using h
    exact (e1.mul e3).add (e2.const_mul _)
  have h2 : ∀ t, 0 ≤ t → Real.exp (2 * s * t) * (2 * s) * N t ^ 2 + Real.exp (2 * s * t) * (2 * N t * N' t) + 4 * M * Q * (Real.exp (-(1 / 2 * t)) * (-(1 / 2))) ≤ 0 := fun t ht => by
    have e1 : 2 * N t * N' t ≤ -(2 * s) * N t ^ 2 + 2 * M * (Q * Real.exp (-t)) := by
      have f1 : N t * (N' t + θ * N t) ≤ M * (Q * Real.exp (-t)) :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hN t ht) (hq t ht) (abs_nonneg _) hM)
      nlinarith [mul_nonneg (sub_nonneg.2 hsθ) (sq_nonneg (N t))]
    have e2 : Real.exp (2 * s * t) * Real.exp (-t) ≤ Real.exp (-(1 / 2 * t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have e3 := mul_le_mul_of_nonneg_left e1 (Real.exp_pos (2 * s * t)).le
    have e4 := mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg zero_le_two hM) hQ)
    nlinarith
  have h3 : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht; exact (h1 t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [(h1 t (le_of_lt ht)).deriv]; exact h2 t (le_of_lt ht)
  have h4 := h3 (Set.self_mem_Ici) (Set.mem_Ici.2 ht) ht
  simp only [ψ, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at h4
  have h5 : N 0 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hN 0 le_rfl) 2
  have h6 : 0 ≤ 4 * M * Q * Real.exp (-(1 / 2 * t)) := by positivity
  have h7 : Real.exp (2 * s * t) * N t ^ 2 ≤ M ^ 2 + 4 * M * Q := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-(2 * s * t))).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h8

end OBEDGE.Abs

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE.Abs

section Facet

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the hyperplane orthogonal to `u` -/
noncomputable abbrev Kf (u : E) : Submodule ℝ E := (ℝ ∙ u)ᗮ

theorem mem_Kf {u v : E} : v ∈ Kf u ↔ ⟪u, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right

/-- the orthogonal projection to `Kf u` -/
noncomputable def pj (u : E) : E →L[ℝ] Kf u :=
  (ContinuousLinearMap.id ℝ E - (⟪u, u⟫)⁻¹ • (innerSL ℝ u).smulRight u).codRestrict (Kf u) fun v => by
    rw [mem_Kf]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right, inner_smul_right]
    by_cases h : u = 0
    · simp [h]
    · have : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 h
      field_simp; ring

theorem pj_coe (u v : E) : (pj u v : E) = v - (⟪u, u⟫⁻¹ * ⟪u, v⟫) • u := by
  simp only [pj, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

theorem pj_inner (u v : E) (y : Kf u) : ⟪pj u v, y⟫ = ⟪v, (y : E)⟫ := by
  rw [Submodule.coe_inner, pj_coe, inner_sub_left, real_inner_smul_left, mem_Kf.1 y.2, mul_zero, sub_zero]

theorem pj_self (u : E) (y : Kf u) : pj u (y : E) = y := Subtype.ext (by rw [pj_coe, mem_Kf.1 y.2, mul_zero, zero_smul, sub_zero])

theorem pj_line (u : E) (r : ℝ) : pj u (r • u) = 0 := Subtype.ext (by
  rw [pj_coe, inner_smul_right]
  by_cases h : u = 0
  · simp [h]
  · have : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 h
    rw [mul_left_comm, inv_mul_cancel₀ this, mul_one, sub_self]; rfl)

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}

/-- the open facet of the wall `j` -/
def Fa (a : J → E) (j : J) : Set E := {y | ⟪a j, y⟫ = 0 ∧ ∀ k, k ≠ j → 0 < ⟪a k, y⟫}

theorem Fa_sub {j : J} : Fa a j ⊆ Cl a := fun y hy k => by
  by_cases h : k = j
  · subst h; exact hy.1.ge
  · exact (hy.2 k h).le

/-- the frame vector `b i` is a multiple of the wall vector `a j` -/
def Sg (o : J → E) (b : ι → E) (j : J) (i : ι) : Prop := ∀ k, k ≠ j → ⟪b i, o k⟫ = 0

namespace Fr

variable (F : Fr a o b T)

include F

theorem sg_eq {j : J} {i : ι} (h : Sg o b j i) : b i = ⟪b i, o j⟫ • a j := by
  refine ext_inner_right ℝ fun v => ?_
  rw [F.inner_b, Finset.sum_eq_single j (fun k _ hk => by rw [h k hk, mul_zero]) (fun h => absurd (Finset.mem_univ j) h), real_inner_smul_left, mul_comm]

theorem sg_pj {j : J} {i : ι} (h : Sg o b j i) : pj (a j) (b i) = 0 := by rw [F.sg_eq h, pj_line]

theorem sg_pos {j : J} {i : ι} (h : ¬ Sg o b j i) {y : E} (hy : y ∈ Fa a j) : 0 < ⟪b i, y⟫ := by
  unfold Sg at h; push Not at h
  obtain ⟨k, hk, h1⟩ := h
  rw [F.inner_b]
  refine Finset.sum_pos' (fun l _ => mul_nonneg (Fa_sub hy l) (F.nonneg i l)) ⟨k, Finset.mem_univ k, mul_pos (hy.2 k hk) (lt_of_le_of_ne (F.nonneg i k) (Ne.symm h1))⟩

theorem a_ne (j : J) : a j ≠ 0 := fun h => by have := F.one j; rw [h, inner_zero_left] at this; exact zero_ne_one this

/-- the chamber data of a facet -/
theorem facet (j : J) : Fr (fun k : {k // k ≠ j} => pj (a j) (a k)) (fun k : {k // k ≠ j} => (⟨o k, mem_Kf.2 (F.dual j k (Ne.symm k.2))⟩ : Kf (a j))) (fun i => pj (a j) (b i)) T where
  dual k l h := by rw [pj_inner]; exact F.dual k l fun h1 => h (Subtype.ext h1)
  one k := by rw [pj_inner]; exact F.one k
  exp x := Subtype.ext (by
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, pj_inner]
    have h := F.exp (x : E)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, mem_Kf.1 x.2, zero_smul, zero_add] at h
    exact h)
  nonneg i k := by rw [pj_inner]; exact F.nonneg i k
  simple k := by obtain ⟨i, hi⟩ := F.simple k; exact ⟨i, by rw [hi]⟩
  tight v := by
    have h := congrArg (pj (a j)) (F.tight (v : E))
    rw [map_sum, map_smul, pj_self] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [pj_inner, map_smul]

end Fr

open Classical in
/-- the size of the regular part of the system near the facet `j` -/
noncomputable def cf (o : J → E) (b : ι → E) (j : J) (x : E) : ℝ := ∑ i, if Sg o b j i then 0 else ‖b i‖ ^ 3 / ⟪b i, x⟫

theorem Fr.cf_cont (F : Fr a o b T) {j : J} {y : E} (hy : y ∈ Fa a j) : ContinuousAt (cf o b j) y := by
  classical
  unfold cf
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases h : Sg o b j i
  · simp only [if_pos h]; exact tendsto_const_nhds
  · simp only [if_neg h]
    have h1 : ContinuousAt (fun x : E => ⟪b i, x⟫) y := (continuous_const.inner continuous_id).continuousAt
    exact (continuousAt_const.div h1 (F.sg_pos h hy).ne')

theorem Fr.cf_nonneg (F : Fr a o b T) {j : J} {x : E} (hx : x ∈ Cl a) : 0 ≤ cf o b j x := by
  classical
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (by positivity) (F.b_nonneg i hx)

theorem Fr.cf_anti (F : Fr a o b T) {j : J} {y v : E} (hy : y ∈ Fa a j) (hv : v ∈ Cl a) : cf o b j (y + v) ≤ cf o b j y := by
  classical
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact le_rfl
  · refine div_le_div_of_nonneg_left (by positivity) (F.sg_pos h hy) ?_
    rw [inner_add_right]; exact le_add_of_nonneg_right (F.b_nonneg i hv)

/-- a sum with the coefficients of the system, without the singular terms -/
theorem Fr.sum_bound (F : Fr a o b T) (hμ : 0 ≤ μ) {j : J} {x v ξ : E} (hx : x ∈ Ch a) {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G)
    (hL : ∀ i, Sg o b j i → L (b i) = 0) : ‖L (Om b μ x v ξ)‖ ≤ μ * ‖v‖ * ‖L‖ * ‖ξ‖ * cf o b j x := by
  classical
  rw [Om_apply, map_sum, cf, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul]
  split_ifs with h
  · rw [hL i h, smul_zero, norm_zero, mul_zero]
  · by_cases h0 : b i = 0
    · simp [h0]
    · have h1 := F.b_pos h0 hx
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hμ, abs_of_pos h1]
      have e1 : |⟪b i, v⟫| ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have e2 : |⟪b i, ξ⟫| ≤ ‖b i‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      have e3 : ‖L (b i)‖ ≤ ‖L‖ * ‖b i‖ := L.le_opNorm _
      calc μ * (|⟪b i, v⟫| / ⟪b i, x⟫) * |⟪b i, ξ⟫| * ‖L (b i)‖
          ≤ μ * ((‖b i‖ * ‖v‖) / ⟪b i, x⟫) * (‖b i‖ * ‖ξ‖) * (‖L‖ * ‖b i‖) := by gcongr
        _ = μ * ‖v‖ * ‖L‖ * ‖ξ‖ * (‖b i‖ ^ 3 / ⟪b i, x⟫) := by ring

/-- the singular terms along the edge `o j` -/
theorem Fr.sing (F : Fr a o b T) (hμ : 0 ≤ μ) {j : J} {y v : E} (hy : y ∈ Fa a j) {r : ℝ} (hr : 0 < r) :
    |⟪a j, Om b μ (y + r • o j) v (r • o j)⟫ - (open Classical in μ * ⟪a j, a j⟫ * ∑ i, if Sg o b j i then ⟪b i, o j⟫ ^ 2 else 0) * ⟪a j, v⟫| ≤
      μ * ‖v‖ * ‖a j‖ * (r * ‖o j‖) * cf o b j y := by
  classical
  have hx : y + r • o j ∈ Ch a := fun k => by
    rw [inner_add_right, inner_smul_right]
    by_cases h : k = j
    · subst h; rw [hy.1, F.one, zero_add, mul_one]; exact hr
    · rw [F.dual k j h, mul_zero, add_zero]; exact hy.2 k h
  have h1 : ⟪a j, Om b μ (y + r • o j) v (r • o j)⟫ - (μ * ⟪a j, a j⟫ * ∑ i, if Sg o b j i then ⟪b i, o j⟫ ^ 2 else 0) * ⟪a j, v⟫ =
      ∑ i, if Sg o b j i then 0 else (μ * (⟪b i, v⟫ / ⟪b i, y + r • o j⟫) * ⟪b i, r • o j⟫) * ⟪a j, b i⟫ := by
    rw [Om_apply, inner_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    split_ifs with h
    · have h2 := F.sg_eq h
      set β := ⟪b i, o j⟫ with hβ
      have e1 : ⟪b i, v⟫ = β * ⟪a j, v⟫ := by rw [h2, real_inner_smul_left]
      have e2 : ⟪b i, y + r • o j⟫ = β * r := by rw [h2, real_inner_smul_left, inner_add_right, inner_smul_right, hy.1, F.one]; ring
      have e3 : ⟪b i, r • o j⟫ = r * β := by rw [inner_smul_right]
      have e4 : ⟪a j, b i⟫ = β * ⟪a j, a j⟫ := by rw [h2, inner_smul_right]
      rw [e1, e2, e3, e4]
      by_cases h0 : β = 0
      · simp [h0]
      · field_simp; ring
    · simp
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.cf_anti hy (smul_mem_Cl hr.le (F.edge_mem j))) (by positivity))
  rw [cf, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · simp
  · by_cases h0 : b i = 0
    · simp [h0]
    · have h2 := F.b_pos h0 hx
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hμ, abs_of_pos h2]
      have e1 : |⟪b i, v⟫| ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have e2 : |⟪b i, r • o j⟫| ≤ ‖b i‖ * (r * ‖o j‖) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have e3 : |⟪a j, b i⟫| ≤ ‖a j‖ * ‖b i‖ := abs_real_inner_le_norm _ _
      calc μ * (|⟪b i, v⟫| / ⟪b i, y + r • o j⟫) * |⟪b i, r • o j⟫| * |⟪a j, b i⟫|
          ≤ μ * ((‖b i‖ * ‖v‖) / ⟪b i, y + r • o j⟫) * (‖b i‖ * (r * ‖o j‖)) * (‖a j‖ * ‖b i‖) := by gcongr
        _ = μ * ‖v‖ * ‖a j‖ * (r * ‖o j‖) * (‖b i‖ ^ 3 / ⟪b i, y + r • o j⟫) := by ring

end Facet

end OBEDGE.Abs

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE.Abs

section Lim

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}

open Classical in
/-- the exponent of the normal part at the wall `j` -/
noncomputable def th (a o : J → E) (b : ι → E) (μ : ℝ) (j : J) : ℝ := μ * ⟪a j, a j⟫ * ∑ i, if Sg o b j i then ⟪b i, o j⟫ ^ 2 else 0

theorem Fr.th_pos (F : Fr a o b T) (hμ : 0 < μ) (j : J) : 0 < th a o b μ j := by
  classical
  refine mul_pos (mul_pos hμ (real_inner_self_pos.2 (F.a_ne j))) ?_
  obtain ⟨i, hi⟩ := F.simple j
  refine Finset.sum_pos' (fun i _ => by split_ifs <;> positivity) ⟨i, Finset.mem_univ i, ?_⟩
  have h : Sg o b j i := fun k hk => by rw [hi]; exact F.dual j k (Ne.symm hk)
  rw [if_pos h, hi, F.one]; norm_num

/-- the projection along the edge `o j` to the wall `j` -/
theorem Fr.foot (F : Fr a o b T) {j : J} {x : E} (hx : x ∈ Ch a) : x - ⟪a j, x⟫ • o j ∈ Fa a j :=
  ⟨by rw [inner_sub_right, inner_smul_right, F.one, mul_one, sub_self], fun k hk => by rw [inner_sub_right, inner_smul_right, F.dual k j hk, mul_zero, sub_zero]; exact hx k⟩

/-- **the normal part of the gradient tends to `0` at an open facet** -/
theorem Flat.normal (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) {j : J} {y : E} (hy : y ∈ Fa a j) :
    Tendsto (fun x => ⟪a j, w x⟫) (𝓝[Ch a] y) (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := H.bdd F hμ.le (‖y‖ + 1 + ‖o j‖)
  set C := cf o b j y + 1 with hC
  have hC0 : 0 ≤ C := add_nonneg (F.cf_nonneg (Fa_sub hy)) zero_le_one
  set θ := th a o b μ j with hθ
  have hθ0 : 0 < θ := F.th_pos hμ j
  set s := min θ (1 / 4) with hs
  have hs0 : 0 < s := lt_min hθ0 (by norm_num)
  set M := ‖a j‖ * K with hM
  set Q := μ * K * ‖a j‖ * ‖o j‖ * C with hQ
  have hM0 : 0 ≤ M := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have key : ∀ y' ∈ Fa a j, ‖y'‖ ≤ ‖y‖ + 1 → cf o b j y' ≤ C → ∀ t, 0 ≤ t → ⟪a j, w (y' + Real.exp (-t) • o j)⟫ ^ 2 ≤ Real.exp (-(2 * s * t)) * (M ^ 2 + 4 * M * Q) := by
    intro y' hy' hn hc t ht
    have hx : ∀ t : ℝ, y' + Real.exp (-t) • o j ∈ Ch a := fun t k => by
      rw [inner_add_right, inner_smul_right]
      by_cases h : k = j
      · subst h; rw [hy'.1, F.one, zero_add, mul_one]; exact Real.exp_pos _
      · rw [F.dual k j h, mul_zero, add_zero]; exact hy'.2 k h
    have hw : ∀ t, 0 ≤ t → ‖w (y' + Real.exp (-t) • o j)‖ ≤ K := fun t ht => hK _ (hx t) (by
      refine (norm_add_le _ _).trans (add_le_add hn ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)))
    refine decay (θ := θ) (N := fun t => ⟪a j, w (y' + Real.exp (-t) • o j)⟫)
      (N' := fun t => ⟪a j, Om b μ (y' + Real.exp (-t) • o j) (w (y' + Real.exp (-t) • o j)) (-(Real.exp (-t) • o j))⟫) hs0 (min_le_left _ _) (min_le_right _ _) hM0 hQ0 ?_ ?_ ?_ ht
    · intro t _
      have h1 : HasDerivAt (fun t : ℝ => y' + Real.exp (-t) • o j) (-(Real.exp (-t) • o j)) t := by
        have h := (((hasDerivAt_id t).neg.exp).smul_const (o j)).const_add y'
        simpa using h
      have h2 := (H.sys _ (hx t)).comp_hasDerivAt t h1
      have h3 := (hasDerivAt_const t (a j)).inner ℝ h2
      simpa using h3
    · intro t ht
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw t ht) (norm_nonneg _))
    · intro t ht
      have h1 := F.sing hμ.le (v := w (y' + Real.exp (-t) • o j)) hy' (Real.exp_pos (-t))
      have h2 : ⟪a j, Om b μ (y' + Real.exp (-t) • o j) (w (y' + Real.exp (-t) • o j)) (-(Real.exp (-t) • o j))⟫ + θ * ⟪a j, w (y' + Real.exp (-t) • o j)⟫ =
          -(⟪a j, Om b μ (y' + Real.exp (-t) • o j) (w (y' + Real.exp (-t) • o j)) (Real.exp (-t) • o j)⟫ - θ * ⟪a j, w (y' + Real.exp (-t) • o j)⟫) := by
        rw [map_neg, inner_neg_right]; ring
      rw [h2, abs_neg]
      refine h1.trans ?_
      have h3 := hw t ht
      have h4 := F.cf_nonneg (o := o) (b := b) (j := j) (Fa_sub hy')
      calc μ * ‖w (y' + Real.exp (-t) • o j)‖ * ‖a j‖ * (Real.exp (-t) * ‖o j‖) * cf o b j y' ≤ μ * K * ‖a j‖ * (Real.exp (-t) * ‖o j‖) * C := by gcongr
        _ = Q * Real.exp (-t) := by rw [hQ]; ring
  have hft : ContinuousAt (fun x : E => x - ⟪a j, x⟫ • o j) y := (continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)).continuousAt
  have hfy : y - ⟪a j, y⟫ • o j = y := by rw [hy.1, zero_smul, sub_zero]
  have e1 : ∀ᶠ x in 𝓝 y, ‖x - ⟪a j, x⟫ • o j‖ ≤ ‖y‖ + 1 := by
    have h0 : ‖y - ⟪a j, y⟫ • o j‖ < ‖y‖ + 1 := by rw [hfy]; linarith
    exact hft.norm.tendsto.eventually (eventually_le_nhds h0)
  have e2 : ∀ᶠ x in 𝓝 y, cf o b j (x - ⟪a j, x⟫ • o j) ≤ C := by
    have h1 : ContinuousAt (cf o b j) (y - ⟪a j, y⟫ • o j) := by rw [hfy]; exact F.cf_cont hy
    have h0 : cf o b j (y - ⟪a j, y⟫ • o j) < C := by rw [hfy, hC]; linarith
    exact (h1.comp (f := fun x : E => x - ⟪a j, x⟫ • o j) hft).tendsto.eventually (eventually_le_nhds h0)
  have h0 : ContinuousAt (fun x : E => ⟪a j, x⟫) y := (continuous_const.inner continuous_id).continuousAt
  have e3 : ∀ᶠ x in 𝓝 y, ⟪a j, x⟫ ≤ 1 := by
    have h1 : ⟪a j, y⟫ < 1 := by rw [hy.1]; exact one_pos
    exact h0.tendsto.eventually (eventually_le_nhds h1)
  have hr : Tendsto (fun x : E => ⟪a j, x⟫) (𝓝[Ch a] y) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := h0.tendsto; simp only [hy.1] at h; exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using hx j
  have hb : Tendsto (fun x : E => Real.exp (-(2 * s * -Real.log ⟪a j, x⟫)) * (M ^ 2 + 4 * M * Q)) (𝓝[Ch a] y) (𝓝 0) := by
    have h1 : Tendsto (fun x : E => 2 * s * -Real.log ⟪a j, x⟫) (𝓝[Ch a] y) atTop :=
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hr)).const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const (M ^ 2 + 4 * M * Q)
    rw [zero_mul] at h2
    exact h2
  have hsq : Tendsto (fun x => ⟪a j, w x⟫ ^ 2) (𝓝[Ch a] y) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x => sq_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3] with x hx h1 h2 h3
    have h4 := key _ (F.foot hx) h1 h2 (-Real.log ⟪a j, x⟫) (neg_nonneg.2 (Real.log_nonpos (hx j).le h3))
    rw [neg_neg, Real.exp_log (hx j), sub_add_cancel] at h4
    exact h4
  have h5 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h5
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h5.congr fun x => ?_)
  simp only [Function.comp_apply, Real.sqrt_sq_eq_abs]

/-- **the gradient extends continuously to each open facet, and its value there is tangent to the facet** -/
theorem Flat.lim (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) {j : J} {y : E} (hy : y ∈ Fa a j) :
    ∃ W : Kf (a j), Tendsto w (𝓝[Ch a] y) (𝓝 (W : E)) := by
  obtain ⟨K, hK0, hK⟩ := H.bdd F hμ.le (‖y‖ + 1)
  set C := cf o b j y + 1 with hC
  have hC0 : 0 ≤ C := add_nonneg (F.cf_nonneg (Fa_sub hy)) zero_le_one
  have e1 : ∀ᶠ x in 𝓝 y, cf o b j x ≤ C := (F.cf_cont hy).eventually (ge_mem_nhds (by rw [hC]; linarith))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (Metric.ball_mem_nhds y one_pos))
  set s := Ch a ∩ Metric.ball y δ with hs
  have hsc : Convex ℝ s := convex_Ch.inter (convex_ball y δ)
  have hL0 : 0 ≤ μ * K * ‖pj (a j)‖ * C := by positivity
  have hL : LipschitzOnWith (Real.toNNReal (μ * K * ‖pj (a j)‖ * C)) (fun x => pj (a j) (w x)) s := by
    refine hsc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f' := fun x => (pj (a j)).comp (Om b μ x (w x)))
      (fun x hx => ((pj (a j)).hasFDerivAt.comp x (H.sys x hx.1)).hasFDerivWithinAt) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL0]
    refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun ξ => ?_
    have h1 := F.sum_bound (v := w x) (ξ := ξ) (o := o) (j := j) hμ.le hx.1 (pj (a j)) fun i hi => F.sg_pj hi
    have h2 := hb x hx.2
    have h3 : ‖w x‖ ≤ K := hK x hx.1 (by
      have h4 : ‖x - y‖ < 1 := mem_ball_iff_norm.1 h2.2
      have h5 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      linarith)
    have h4 := F.cf_nonneg (o := o) (b := b) (j := j) (Ch_sub hx.1)
    refine h1.trans ?_
    calc μ * ‖w x‖ * ‖pj (a j)‖ * ‖ξ‖ * cf o b j x ≤ μ * K * ‖pj (a j)‖ * ‖ξ‖ * C := by gcongr; exact h2.1
      _ = μ * K * ‖pj (a j)‖ * C * ‖ξ‖ := by ring
  obtain ⟨g, hg, hgs⟩ := hL.extend_finite_dimension
  have h1 : Tendsto (fun x => pj (a j) (w x)) (𝓝[Ch a] y) (𝓝 (g y)) := by
    have h2 : Tendsto g (𝓝[Ch a] y) (𝓝 (g y)) := (hg.continuous.tendsto y).mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ)] with x h3 h4 using (hgs ⟨h3, h4⟩).symm
  refine ⟨g y, ?_⟩
  have h2 : Tendsto (fun x => ((pj (a j) (w x) : Kf (a j)) : E) + (⟪a j, a j⟫⁻¹ * ⟪a j, w x⟫) • a j) (𝓝[Ch a] y) (𝓝 ((g y : E) + (⟪a j, a j⟫⁻¹ * 0) • a j)) :=
    ((continuous_subtype_val.tendsto _).comp h1).add (((H.normal F hμ hy).const_mul _).smul_const _)
  rw [mul_zero, zero_smul, add_zero] at h2
  refine h2.congr fun x => ?_
  rw [pj_coe, sub_add_cancel]

end Lim

end OBEDGE.Abs

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE.Abs

section Restr

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}

theorem facet_Ch {j : J} {y : Kf (a j)} : y ∈ Ch (fun k : {k // k ≠ j} => pj (a j) (a k)) ↔ (y : E) ∈ Fa a j := by
  constructor
  · intro h
    refine ⟨mem_Kf.1 y.2, fun k hk => ?_⟩
    have := h ⟨k, hk⟩
    rwa [pj_inner] at this
  · intro h k
    rw [pj_inner]; exact h.2 k k.2

theorem facet_Cl {j : J} {y : Kf (a j)} : y ∈ Cl (fun k : {k // k ≠ j} => pj (a j) (a k)) ↔ (y : E) ∈ Cl a := by
  constructor
  · intro h k
    by_cases hk : k = j
    · subst hk; exact (mem_Kf.1 y.2).ge
    · have := h ⟨k, hk⟩
      rwa [pj_inner] at this
  · intro h k
    rw [pj_inner]; exact h k

open Classical in
/-- the regular part of the system, projected to the facet -/
noncomputable def Ph (o : J → E) (b : ι → E) (μ : ℝ) (j : J) (u x v : E) : E →L[ℝ] Kf u :=
  ∑ i, (if Sg o b j i then 0 else μ * (⟪b i, v⟫ / ⟪b i, x⟫)) • (innerSL ℝ (b i)).smulRight (pj u (b i))

theorem Fr.Ph_eq (F : Fr a o b T) (j : J) (x v : E) : (pj (a j)).comp (Om b μ x v) = Ph o b μ j (a j) x v := by
  classical
  ext1 ξ
  rw [ContinuousLinearMap.comp_apply, Om_apply, map_sum, Ph, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  split_ifs with h
  · rw [F.sg_pj h, smul_zero, smul_zero, smul_zero]
  · rw [smul_smul]

theorem Fr.Ph_lim (F : Fr a o b T) {j : J} {y : E} (hy : y ∈ Fa a j) {l : Filter E} (hl : l ≤ 𝓝 y) {V : E} (hV : Tendsto w l (𝓝 V)) :
    Tendsto (fun x => Ph o b μ j (a j) x (w x)) l (𝓝 (Ph o b μ j (a j) y V)) := by
  classical
  unfold Ph
  refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ _
  split_ifs with h
  · exact tendsto_const_nhds
  · refine Tendsto.const_mul _ (Tendsto.div ((continuous_const.inner continuous_id).tendsto V |>.comp hV) (((continuous_const.inner continuous_id).tendsto y).mono_left hl) (F.sg_pos h hy).ne')

/-- **the restriction of a flat pair to a facet is a flat pair of the facet** (same `μ`, `κ`) -/
theorem Flat.facet (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) (j : J) :
    ∃ w' : Kf (a j) → Kf (a j), Flat (fun k : {k // k ≠ j} => pj (a j) (a k)) (fun i => pj (a j) (b i)) μ κ (fun y => p (y : E)) w' := by
  classical
  let v := extendFrom (Ch a) w
  have hcl : ∀ {x}, x ∈ Cl a → x ∈ closure (Ch a) := fun {x} hx => by rw [F.closure_Ch]; exact hx
  have t1 : ∀ x ∈ Ch a, Tendsto w (𝓝[Ch a] x) (𝓝 (w x)) := fun x hx => ((H.sys x hx).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have v1 : ∀ x ∈ Ch a, v x = w x := fun x hx => extendFrom_eq (hcl (Ch_sub hx)) (t1 x hx)
  have v2 : ∀ y ∈ Fa a j, Tendsto w (𝓝[Ch a] y) (𝓝 (v y)) ∧ v y ∈ Kf (a j) := fun y hy => by
    obtain ⟨W, hW⟩ := H.lim F hμ hy
    have : v y = W := extendFrom_eq (hcl (Fa_sub hy)) hW
    rw [this]; exact ⟨hW, W.2⟩
  have v3 : ContinuousOn v (Ch a ∪ Fa a j) := by
    refine continuousOn_extendFrom (fun x hx => hcl (hx.elim (fun h => Ch_sub h) fun h => Fa_sub h)) fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨_, t1 x hx⟩
    · exact ⟨_, (v2 x hx).1⟩
  have hopen : IsOpen (Ch (fun k : {k // k ≠ j} => pj (a j) (a k))) := isOpen_Ch
  refine ⟨fun y => pj (a j) (v y), ⟨?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩⟩
  · exact H.cont.comp continuous_subtype_val.continuousOn fun y hy => facet_Cl.1 hy
  ·
    have hyF := facet_Ch.1 hy
    have h1 : HasFDerivWithinAt p (innerSL ℝ (v y)) (closure (Ch a)) y := by
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun x hx => (H.grad x hx).differentiableAt.differentiableWithinAt) convex_Ch isOpen_Ch
        (fun x hx => (H.cont x (by rw [← F.closure_Ch]; exact hx)).mono Ch_sub) ?_
      refine (((innerSL ℝ).continuous.tendsto (v y)).comp (v2 y hyF).1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (H.grad x hx).fderiv.symm
    have h2 : HasFDerivWithinAt (fun y : Kf (a j) => p (y : E)) ((innerSL ℝ (v y)).comp (Kf (a j)).subtypeL) (Subtype.val ⁻¹' closure (Ch a)) y :=
      h1.comp y (Kf (a j)).subtypeL.hasFDerivAt.hasFDerivWithinAt fun x hx => hx
    have h3 := h2.hasFDerivAt (Filter.mem_of_superset (hopen.mem_nhds hy) fun x hx => hcl (Fa_sub (facet_Ch.1 hx)))
    convert h3 using 1
    ext ξ
    rw [innerSL_apply_apply, pj_inner]; rfl
  ·
    have hyF := facet_Ch.1 hy
    have hU : ∀ᶠ x in 𝓝 (y : E), ∀ k, k ≠ j → 0 < ⟪a k, x⟫ := by
      rw [eventually_all]
      intro k
      by_cases hk : k = j
      · exact Eventually.of_forall fun x h => absurd hk h
      · have h1 : ContinuousAt (fun x : E => ⟪a k, x⟫) y := (continuous_const.inner continuous_id).continuousAt
        exact (h1.tendsto.eventually (lt_mem_nhds (hyF.2 k hk))).mono fun x h _ => h
    obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hU
    set s := Ch a ∩ Metric.ball (y : E) δ with hs
    have hso : IsOpen s := isOpen_Ch.inter Metric.isOpen_ball
    have hsn : 𝓝[s] (y : E) ≤ 𝓝[Ch a] (y : E) := nhdsWithin_mono _ Set.inter_subset_left
    have hsub : closure s ⊆ Ch a ∪ Fa a j := fun x hx => by
      have h1 : x ∈ Cl a := by rw [← F.closure_Ch]; exact closure_mono Set.inter_subset_left hx
      have h2 : x ∈ Metric.closedBall (y : E) δ := Metric.closure_ball_subset_closedBall (closure_mono Set.inter_subset_right hx)
      have h3 := hb h2
      by_cases h4 : ⟪a j, x⟫ = 0
      · exact Or.inr ⟨h4, h3⟩
      · refine Or.inl fun k => ?_
        by_cases hk : k = j
        · subst hk; exact lt_of_le_of_ne (h1 k) (Ne.symm h4)
        · exact h3 k hk
    have hd : ∀ x ∈ s, HasFDerivAt (fun x => pj (a j) (v x)) (Ph o b μ j (a j) x (w x)) x := fun x hx => by
      have h1 := (pj (a j)).hasFDerivAt.comp x (H.sys x hx.1)
      rw [F.Ph_eq] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ch.mem_nhds hx.1] with x' hx'
      show pj (a j) (v x') = pj (a j) (w x')
      rw [v1 x' hx']
    have h1 : HasFDerivWithinAt (fun x => pj (a j) (v x)) (Ph o b μ j (a j) y (v y)) (closure s) y := by
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (convex_Ch.inter (convex_ball _ _)) hso (fun x hx => ?_) ?_
      · exact (pj (a j)).continuous.continuousAt.comp_continuousWithinAt ((v3 x (hsub hx)).mono fun x hx => Or.inl hx.1)
      · refine (F.Ph_lim hyF (nhdsWithin_le_nhds) ((v2 y hyF).1.mono_left hsn)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hd x hx).fderiv.symm
    have h2 : HasFDerivWithinAt (fun y : Kf (a j) => pj (a j) (v y)) ((Ph o b μ j (a j) y (v y)).comp (Kf (a j)).subtypeL) (Subtype.val ⁻¹' closure s) y :=
      h1.comp y (Kf (a j)).subtypeL.hasFDerivAt.hasFDerivWithinAt fun x hx => hx
    have h3 := h2.hasFDerivAt (by
      have e1 : Subtype.val ⁻¹' Metric.ball (y : E) δ ∈ 𝓝 y := continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
      filter_upwards [hopen.mem_nhds hy, e1] with x hx hx'
      have h4 := Metric.isOpen_ball.inter_closure (s := Metric.ball (y : E) δ) (t := Ch a) ⟨hx', hcl (Fa_sub (facet_Ch.1 hx))⟩
      rw [Set.inter_comm] at h4
      exact h4)
    convert h3 using 1
    ext1 ξ
    rw [Om_apply, ContinuousLinearMap.comp_apply, Ph, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ((pj (a j) (v y) : Kf (a j)) : E) = v y := congrArg Subtype.val (pj_self (a j) ⟨v y, (v2 y hyF).2⟩)
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, pj_inner, pj_inner, pj_inner, e1, smul_smul]
    split_ifs with h
    · rw [F.sg_pj h, smul_zero, smul_zero]
    · rfl
  ·
    have hyF := facet_Ch.1 hy
    haveI : (𝓝[Ch a] (y : E)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl (Fa_sub hyF))
    have h1 : Tendsto (fun x : E => ⟪w x, x⟫) (𝓝[Ch a] (y : E)) (𝓝 ⟪v y, (y : E)⟫) := (v2 y hyF).1.inner (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h2 : Tendsto (fun x : E => κ * p x) (𝓝[Ch a] (y : E)) (𝓝 (κ * p y)) := ((H.cont y (Fa_sub hyF)).mono Ch_sub).tendsto.const_mul κ
    rw [pj_inner]
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (H.euler x hx).symm

end Restr

end OBEDGE.Abs

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE.Abs

section Ind

variable {ι : Type} [Fintype ι] {T μ κ : ℝ}

/-- a nonzero vector orthogonal to `z`, in dimension at least 2 -/
theorem Fr.orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type} [Fintype J] {a o : J → E} {b : ι → E} (F : Fr a o b T) {j k : J} (hjk : j ≠ k) (z : E) :
    ∃ ξ : E, ξ ≠ 0 ∧ ⟪z, ξ⟫ = 0 := by
  by_cases h : ⟪z, o j⟫ = 0
  · exact ⟨o j, fun h0 => by have := F.one j; rw [h0, inner_zero_right] at this; exact zero_ne_one this, h⟩
  · refine ⟨⟪z, o k⟫ • o j - ⟪z, o j⟫ • o k, fun h0 => h ?_, by rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring⟩
    have h1 := congrArg (fun v => ⟪a k, v⟫) h0
    simp only [inner_sub_right, inner_smul_right, F.dual k j (Ne.symm hjk), F.one, inner_zero_right] at h1
    linarith

/-- **EDGE (1), all faces**: a flat pair with values `≤ 0` at the edges is `≤ 0` on the closed chamber -/
theorem edge_neg (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : Type) [Fintype J] [DecidableEq J]
    (a o : J → E) (b : ι → E) (p : E → ℝ) (w : E → E), Fintype.card J = n → Fr a o b T → Flat a b μ κ p w → (2 ≤ n → 1 < μ * T) → (∀ j, p (o j) ≤ 0) → ∀ x ∈ Cl a, p x ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ J _ _ a o b p w hn F H _ _ x _
    haveI : IsEmpty J := Fintype.card_eq_zero_iff.1 hn
    have h0 : x = 0 := by rw [← F.exp x]; simp
    have h1 := H.euler x fun j => isEmptyElim j
    rw [h0, inner_zero_right] at h1
    rw [h0]
    exact ((mul_eq_zero.1 h1.symm).resolve_left hκ0.ne').le
  | succ n ih =>
    intro E _ _ _ J _ _ a o b p w hn F H hT hp x hx
    have hfac : ∀ j, ∀ y ∈ Cl a, ⟪a j, y⟫ = 0 → p y ≤ 0 := fun j y hy h0 => by
      obtain ⟨w', H'⟩ := H.facet F hμ j
      have hc : Fintype.card {k // k ≠ j} = n := by rw [Fintype.card_subtype_compl, hn, Fintype.card_unique]; omega
      exact ih (Kf (a j)) {k // k ≠ j} _ _ _ _ w' hc (F.facet j) H' (fun h => hT (by omega)) (fun k => hp k) ⟨y, mem_Kf.2 h0⟩ (facet_Cl.2 hy)
    by_contra hpx
    push Not at hpx
    have hJ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
    have hx0 : x ≠ 0 := fun h => by
      obtain ⟨j⟩ := hJ
      exact absurd (hfac j x hx (by rw [h, inner_zero_right])) (not_le.2 hpx)
    haveI : ProperSpace E := FiniteDimensional.proper_real E
    have hcomp : IsCompact (Metric.sphere (0 : E) ‖x‖ ∩ Cl a) := (isCompact_sphere _ _).inter_right isClosed_Cl
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hcomp.exists_isMaxOn ⟨x, mem_sphere_zero_iff_norm.2 rfl, hx⟩ (H.cont.mono Set.inter_subset_right)
    have hz4 : ∀ y ∈ Cl a, ‖y‖ = ‖x‖ → p y ≤ p z := fun y hy hn => hz3 ⟨mem_sphere_zero_iff_norm.2 hn, hy⟩
    have hzn : ‖z‖ = ‖x‖ := mem_sphere_zero_iff_norm.1 hz1
    have hpz : 0 < p z := lt_of_lt_of_le hpx (hz4 x hx rfl)
    have hz : z ∈ Ch a := fun j => lt_of_le_of_ne (hz2 j) fun h => absurd (hfac j z hz2 h.symm) (not_le.2 hpz)
    have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact norm_ne_zero_iff.2 hx0
    rcases Nat.eq_zero_or_pos n with h0 | h0
    ·
      subst h0
      obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hn
      have h1 : z = ⟪a j, z⟫ • o j := by
        conv_lhs => rw [← F.exp z]
        exact Finset.sum_eq_single j (fun k _ hk => absurd (hj k) hk) fun h => absurd (Finset.mem_univ j) h
      have h2 : o j ∈ Ch a := fun k => by rw [hj k, F.one]; exact one_pos
      have h3 := H.p_exp F hκ hκ0.ne' h2 (Real.log ⟪a j, z⟫)
      rw [Real.exp_log (hz j), ← h1] at h3
      rw [h3] at hpz
      exact absurd (hp j) (not_le.2 (pos_of_mul_pos_right hpz (Real.exp_pos _).le))
    · obtain ⟨j, k, hjk⟩ := Fintype.exists_pair_of_one_lt_card (α := J) (by omega)
      obtain ⟨ξ, hξ0, hξ⟩ := F.orth hjk z
      exact H.no_max F hκ0 (hT (by omega)) hz hz0 hξ0 hξ hpz fun y hy hn => hz4 y (Ch_sub hy) (hn.trans hzn)

/-- a flat pair `≥ 0` with a zero in the open chamber is `0` -/
theorem Flat.zero_all {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type} [Fintype J] {a o : J → E} {b : ι → E} {p : E → ℝ} {w : E → E}
    (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 ≤ μ) (hκ0 : 0 < κ) (h0 : ∀ x ∈ Cl a, 0 ≤ p x) {z : E} (hz : z ∈ Ch a) (hpz : p z = 0) : ∀ x ∈ Cl a, p x = 0 := by
  have h1 : IsLocalMin p z := by
    filter_upwards [isOpen_Ch.mem_nhds hz] with x hx
    rw [hpz]; exact h0 x (Ch_sub hx)
  have h2 : w z = 0 := by
    have h3 := h1.hasFDerivAt_eq_zero (H.grad z hz)
    have h4 := DFunLike.congr_fun h3 (w z)
    rw [innerSL_apply_apply] at h4
    exact inner_self_eq_zero.1 h4
  have h3 : ∀ x ∈ Ch a, p x = 0 := fun x hx => by
    have h4 := H.euler x hx
    rw [H.zero F hμ hz h2 hx, inner_zero_left] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hκ0.ne'
  intro x hx
  have h4 : Set.EqOn p (fun _ => 0) (closure (Ch a)) := Set.EqOn.of_subset_closure (s := Ch a) (fun x hx => h3 x hx) (by rw [F.closure_Ch]; exact H.cont) continuousOn_const subset_closure le_rfl
  exact h4 (by rw [F.closure_Ch]; exact hx)

/-- **the zero set of a flat pair `≥ 0`**: a zero in the open face with the edges `A` forces a zero at each edge in `A` -/
theorem edge_zero (hμ : 0 < μ) (hκ0 : 0 < κ) : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : Type) [Fintype J] [DecidableEq J]
    (a o : J → E) (b : ι → E) (p : E → ℝ) (w : E → E), Fintype.card J = n → Fr a o b T → Flat a b μ κ p w → (∀ x ∈ Cl a, 0 ≤ p x) → ∀ z ∈ Cl a, p z = 0 → ∀ k, 0 < ⟪a k, z⟫ → p (o k) = 0 := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ J _ _ a o b p w hn F H _ z _ _ k
    exact absurd (Fintype.card_pos_iff.2 ⟨k⟩) (by omega)
  | succ n ih =>
    intro E _ _ _ J _ _ a o b p w hn F H hp z hz hpz k hk
    by_cases h : ∃ j, ⟪a j, z⟫ = 0
    · obtain ⟨j, hj⟩ := h
      obtain ⟨w', H'⟩ := H.facet F hμ j
      have hc : Fintype.card {k // k ≠ j} = n := by rw [Fintype.card_subtype_compl, hn, Fintype.card_unique]; omega
      have hkj : k ≠ j := fun h => by subst h; exact hk.ne' hj
      exact ih (Kf (a j)) {k // k ≠ j} _ _ _ _ w' hc (F.facet j) H' (fun x hx => hp x (facet_Cl.1 hx)) ⟨z, mem_Kf.2 hj⟩ (facet_Cl.2 hz) hpz ⟨k, hkj⟩ (by rw [pj_inner]; exact hk)
    · push Not at h
      exact H.zero_all F hμ.le hκ0 hp (fun j => lt_of_le_of_ne (hz j) (Ne.symm (h j))) hpz _ (F.edge_mem k)

end Ind

section Edge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p q : E → ℝ} {w v : E → E}

theorem edge_one (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) (hT : 2 ≤ Fintype.card J → 1 < μ * T) (F : Fr a o b T) (H : Flat a b μ κ p w) (h : ∀ j, p (o j) ≤ 0) : ∀ x ∈ Cl a, p x ≤ 0 :=
  edge_neg hμ hκ hκ0 _ E J a o b p w rfl F H hT h

/-- **EDGE (2), uniqueness** -/
theorem edge_uniq (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) (hT : 2 ≤ Fintype.card J → 1 < μ * T) (F : Fr a o b T) (H : Flat a b μ κ p w) (H' : Flat a b μ κ q v) (h : ∀ j, p (o j) = q (o j)) :
    ∀ x ∈ Cl a, p x = q x := fun x hx => by
  have h1 := edge_one hμ hκ hκ0 hT F (H.comb H' 1 (-1)) (fun j => by simp only [h j]; linarith) x hx
  have h2 := edge_one hμ hκ hκ0 hT F (H.comb H' (-1) 1) (fun j => by simp only [h j]; linarith) x hx
  linarith

/-- the same on one wall: values `0` at the edges of the wall give `0` on the wall -/
theorem edge_wall (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) (hT : 2 ≤ Fintype.card J → 1 < μ * T) (F : Fr a o b T) (H : Flat a b μ κ p w) {j : J} (h : ∀ k, k ≠ j → p (o k) = 0) :
    ∀ x ∈ Cl a, ⟪a j, x⟫ = 0 → p x = 0 := fun x hx h0 => by
  obtain ⟨w', H'⟩ := H.facet F hμ j
  have hc : 2 ≤ Fintype.card {k // k ≠ j} → 1 < μ * T := fun h => hT (h.trans (Fintype.card_subtype_le _))
  have hz : Flat (fun k : {k // k ≠ j} => pj (a j) (a k)) (fun i => pj (a j) (b i)) μ κ (fun _ => 0) (fun _ => 0) := by
    have := H'.comb H' 0 0
    simpa using this
  exact edge_uniq hμ hκ hκ0 hc (F.facet j) H' hz (fun k => h k k.2) ⟨x, mem_Kf.2 h0⟩ (facet_Cl.2 hx)

/-- **EDGE (3)** -/
theorem edge_three (hμ : 0 < μ) (hκ : κ = 1 + μ * T) (hκ0 : 0 < κ) (hT : 2 ≤ Fintype.card J → 1 < μ * T) (F : Fr a o b T) (H : Flat a b μ κ p w) {j : J} (h1 : p (o j) = 1) (h : ∀ k, k ≠ j → p (o k) = 0) :
    (∀ x ∈ Cl a, ⟪a j, x⟫ = 0 → p x = 0) ∧ (∀ x ∈ Cl a, ⟪a j, x⟫ ≠ 0 → 0 < p x) ∧
    ∀ (q : E → ℝ) (v : E → E), Flat a b μ κ q v → (∀ x ∈ Cl a, ⟪a j, x⟫ = 0 → q x = 0) → ∀ x ∈ Cl a, q x = q (o j) * p x := by
  have hpos : ∀ x ∈ Cl a, 0 ≤ p x := fun x hx => by
    have h2 := edge_one hμ hκ hκ0 hT F (H.comb H (-1) 0) (fun k => by
      by_cases hk : k = j
      · subst hk; rw [h1]; norm_num
      · rw [h k hk]; norm_num) x hx
    linarith
  refine ⟨edge_wall hμ hκ hκ0 hT F H h, fun x hx hx0 => lt_of_le_of_ne (hpos x hx) fun h0 => ?_, fun q v H' hq x hx => ?_⟩
  · have h2 := edge_zero hμ hκ0 _ E J a o b p w rfl F H hpos x hx h0.symm j (lt_of_le_of_ne (hx j) (Ne.symm hx0))
    rw [h1] at h2; exact one_ne_zero h2
  · have h2 := edge_uniq hμ hκ hκ0 hT F H' (H.comb H (q (o j)) 0) (fun k => by
      by_cases hk : k = j
      · subst hk; rw [h1]; ring
      · rw [h k hk, hq _ (F.edge_mem k) (F.dual j k (Ne.symm hk))]; ring) x hx
    rw [h2]; ring

end Edge

end OBEDGE.Abs

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

section Trace

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the positive roots, as labels -/
abbrev PL (cs : CoxeterSystem M W) : Type := {u : Lbl cs // IsNonneg u.1}

noncomputable instance : Fintype (PL cs) := Fintype.ofFinite _

theorem PL_mem (u : PL cs) : u.1.1 ∈ positiveRoots cs := by
  refine ((F16.CpfApi.mem_aPos cs _).1 u.1.2).resolve_right ?_
  rintro ⟨i, h⟩
  have h1 := u.2 i
  rw [h] at h1
  simp [simpleRoot] at h1
  linarith

theorem PL_one (u : PL cs) : F16.CoxeterMatrix.geometricForm M u.1.1 u.1.1 = 1 := F73.RootApi.form_root_self cs (PL_mem cs u).1

theorem sum_PL {X : Type} [AddCommMonoid X] (f : (B →₀ ℝ) → X) : (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then f u.1 else 0) = ∑ u : PL cs, f u.1.1 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun u => by simp) fun u : Lbl cs => f u.1

theorem finsum_PL {X : Type} [AddCommMonoid X] (f : (B →₀ ℝ) → X) : ∑ᶠ a ∈ positiveRoots cs, f a = ∑ u : PL cs, f u.1.1 := by
  have h : positiveRoots cs = Set.range (fun u : PL cs => u.1.1) := by
    ext a
    constructor
    · intro ha; exact ⟨⟨⟨a, (F16.CpfApi.mem_aPos cs a).2 (Or.inl ha)⟩, ha.2⟩, rfl⟩
    · rintro ⟨u, rfl⟩; exact PL_mem cs u
  have hi : Function.Injective (fun u : PL cs => u.1.1) := fun u v h => Subtype.ext (Subtype.ext h)
  rw [h, finsum_mem_range hi, finsum_eq_sum_of_fintype]

theorem trace_one (hM : IsIrreducible M) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    ∑ u : PL cs, F16.CoxeterMatrix.geometricForm M u.1.1 v • u.1.1 = ((χ.order : ℝ) / 2) • v := by
  have h := (REM7.CX.coxsum B W M cs).1 hM χ v
  rw [finsum_PL cs fun a => (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a] at h
  have h2 : (2 : ℝ) • ∑ u : PL cs, F16.CoxeterMatrix.geometricForm M u.1.1 v • u.1.1 = (χ.order : ℝ) • v := by
    rw [← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [PL_one, div_one, smul_smul]
  have h3 := congrArg (fun y => (1 / 2 : ℝ) • y) h2
  simp only [smul_smul] at h3
  norm_num at h3
  rw [h3]; congr 1; ring

/-- the trace of `y ↦ ∑ g(b, y) P b` on `Y`, for a tight frame `b` with the constant `c` and the orthogonal projection `P` to `Y` -/
theorem trace_gen {V ι : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype ι] (g : LinearMap.BilinForm ℝ V) (hg : ∀ v, v ≠ 0 → g v v ≠ 0) (b : ι → V) {c : ℝ}
    (hb : ∀ v, ∑ i, g (b i) v • b i = c • v) (Y : Submodule ℝ V) (P : V → V) (hP : ∀ v, P v ∈ Y ∧ ∀ y ∈ Y, g (P v) y = g v y) : ∑ i, g (P (b i)) (P (b i)) = c * Module.finrank ℝ Y := by
  let f : Y →ₗ[ℝ] Y := ∑ i, (g (b i) ∘ₗ Y.subtype).smulRight (⟨P (b i), (hP _).1⟩ : Y)
  have hf : f = c • LinearMap.id := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    have h1 : ((f y : Y) : V) = ∑ i, g (b i) y • P (b i) := by
      simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_sum, Submodule.coe_smul]
    set d : V := (f y : V) - c • (y : V) with hd
    have hdY : d ∈ Y := Y.sub_mem (f y).2 (Y.smul_mem _ y.2)
    have h2 : ∀ y' ∈ Y, g d y' = 0 := fun y' hy' => by
      have h3 := congrArg (fun x => g x y') (hb (y : V))
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h3
      rw [hd, h1, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, ← h3, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, (hP (b i)).2 y' hy']
    have h4 : d = 0 := by
      by_contra h0
      exact hg d h0 (h2 d hdY)
    exact sub_eq_zero.1 h4
  have h1 := congrArg (LinearMap.trace ℝ Y) hf
  rw [map_smul, LinearMap.trace_id, smul_eq_mul] at h1
  simp only [f, map_sum, LinearMap.trace_smulRight, LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [Finset.sum_congr rfl fun i _ => (hP (b i)).2 _ (hP (b i)).1, h1]

/-- **TRACE (T2)** -/
theorem trace_two (hM : IsIrreducible M) (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (P : (B →₀ ℝ) → (B →₀ ℝ))
    (hP : ∀ v, P v ∈ Y ∧ ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M (P v) y = F16.CoxeterMatrix.geometricForm M v y) :
    ∑ u : PL cs, F16.CoxeterMatrix.geometricForm M (P u.1.1) (P u.1.1) = (χ.order : ℝ) * Module.finrank ℝ Y / 2 := by
  rw [trace_gen (F16.CoxeterMatrix.geometricForm M) (fun v hv => (F16.Glue.geometricForm_pos cs v hv).ne') (fun u : PL cs => u.1.1) (trace_one cs hM χ) Y P hP]; ring

/-- the simple roots are positive labels -/
noncomputable def simP (i : B) : PL cs := ⟨⟨simpleRoot i, (F16.CpfApi.mem_aPos cs _).2 (Or.inl ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => by
  rw [simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num⟩)⟩, fun j => by simp only [simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num⟩

theorem simP_val (i : B) : (simP cs i).1.1 = simpleRoot i := rfl

theorem trace_sq (hM : IsIrreducible M) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    ∑ u : PL cs, F16.CoxeterMatrix.geometricForm M u.1.1 v ^ 2 = (χ.order : ℝ) / 2 * F16.CoxeterMatrix.geometricForm M v v := by
  have h3 := congrArg (fun x => F16.CoxeterMatrix.geometricForm M x v) (trace_one cs hM χ v)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- the Coxeter number is at least 2, and more than 2 in rank at least 2 -/
theorem order_ge (hM : IsIrreducible M) (χ : Bicolouring cs) : 0 < (χ.order : ℝ) / 2 := by
  obtain ⟨⟨i⟩, -⟩ := id hM
  have h := trace_sq cs hM χ (simpleRoot i)
  have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self i
  rw [h1, mul_one] at h
  have h2 := Finset.single_le_sum (f := fun u : PL cs => F16.CoxeterMatrix.geometricForm M u.1.1 (simpleRoot i) ^ 2) (fun u _ => sq_nonneg _) (Finset.mem_univ (simP cs i))
  rw [h] at h2
  simp only [simP_val, h1] at h2
  linarith

theorem order_gt (hM : IsIrreducible M) (χ : Bicolouring cs) (hB : 2 ≤ Fintype.card B) : 1 < (χ.order : ℝ) / 2 := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := B) (by omega)
  have hadj : ∃ k, k ≠ i ∧ F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot i) ≠ 0 := by
    obtain ⟨w⟩ := hM.2.preconnected i j
    cases w with
    | nil => exact absurd rfl hij
    | @cons _ k _ hk _ =>
      obtain ⟨hne, h4⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hk
      refine ⟨k, Ne.symm hne, fun h => ?_⟩
      have h5 := (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) k i (Ne.symm hne)).1 h
      rcases h4 with h4 | h4
      · exact h4 (by rw [M.symmetric]; exact h5)
      · exact h4 h5
  obtain ⟨k, hki, hk⟩ := hadj
  have h := trace_sq cs hM χ (simpleRoot i)
  have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self i
  rw [h1, mul_one] at h
  have hne : simP cs i ≠ simP cs k := fun h => hki (by
    have h2 := congrArg (fun u : PL cs => u.1.1 k) h
    simp only [simP_val, simpleRoot, Finsupp.single_eq_same] at h2
    by_contra h3
    rw [Finsupp.single_eq_of_ne h3] at h2
    exact zero_ne_one h2)
  have h2 := Finset.add_le_sum (f := fun u : PL cs => F16.CoxeterMatrix.geometricForm M u.1.1 (simpleRoot i) ^ 2) (fun u _ => sq_nonneg _) (Finset.mem_univ (simP cs i)) (Finset.mem_univ (simP cs k)) hne
  rw [h] at h2
  simp only [simP_val, h1] at h2
  have h3 : 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot i) ^ 2 := by positivity
  linarith

end Trace

end OBEDGE

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

section Model

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the Euclidean space of dimension `|B|` -/
abbrev EV (B : Type) [Fintype B] := EuclideanSpace ℝ (Fin (Fintype.card B))

include cs in
/-- the reflection form is the scalar product in suitable coordinates -/
theorem ex_model : ∃ φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B, ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y := by
  have hn : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := by simp
  let core : InnerProductSpace.Core ℝ (B →₀ ℝ) :=
    { inner := fun x y => F16.CoxeterMatrix.geometricForm M x y
      conj_inner_symm := fun x y => by simpa using F16.Glue.geometricForm_comm y x
      re_inner_nonneg := fun x => by
        by_cases h : x = 0
        · subst h; simp
        · simpa using (F16.Glue.geometricForm_pos cs x h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x h => by
        by_contra h0
        exact (F16.Glue.geometricForm_pos cs x h0).ne' h }
  let _ : NormedAddCommGroup (B →₀ ℝ) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (B →₀ ℝ) := InnerProductSpace.ofCore core.toCore
  let b := (stdOrthonormalBasis ℝ (B →₀ ℝ)).reindex (finCongr hn)
  exact ⟨b.repr.toLinearEquiv, fun x y => b.repr.inner_map_map x y⟩

variable (φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B)

/-- the model as a map of the coordinate space -/
noncomputable def Psi : (B → ℝ) ≃L[ℝ] EV B := ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.trans φ).toContinuousLinearEquiv

theorem Psi_apply (x : B → ℝ) : Psi φ x = φ (Finsupp.equivFunOnFinite.symm x) := rfl

theorem Psi_coe (u : B →₀ ℝ) : Psi φ u = φ u := by
  rw [Psi_apply]; congr 1; ext i; rfl

theorem Psi_symm (u : B →₀ ℝ) : (Psi φ).symm (φ u) = u := by rw [← Psi_coe, ContinuousLinearEquiv.symm_apply_apply]

theorem prR_apply (u : B →₀ ℝ) (x : B → ℝ) : prR M u x = ∑ i, F16.CoxeterMatrix.geometricForm M u (simpleRoot i) * x i := by
  simp [prR]

theorem prR_coe (u v : B →₀ ℝ) : prR M u v = F16.CoxeterMatrix.geometricForm M u v := by rw [prR_apply, CLFOLDOPP.form_sum u v]

variable {φ} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y)

include hφ

theorem inner_Psi (u : B →₀ ℝ) (x : B → ℝ) : ⟪φ u, Psi φ x⟫ = prR M u x := by
  rw [Psi_apply, hφ, ← prR_coe]; rfl

theorem inner_symm (u : B →₀ ℝ) (y : EV B) : prR M u ((Psi φ).symm y) = ⟪φ u, y⟫ := by
  rw [← inner_Psi hφ, ContinuousLinearEquiv.apply_symm_apply]

theorem mem_oCh {x : B → ℝ} : x ∈ oCh M ↔ Psi φ x ∈ Abs.Ch (fun j => φ (simpleRoot j)) :=
  forall_congr' fun j => by rw [inner_Psi hφ]

theorem mem_cCh {x : B → ℝ} : x ∈ cCh M ↔ Psi φ x ∈ Abs.Cl (fun j => φ (simpleRoot j)) :=
  forall_congr' fun j => by rw [inner_Psi hφ]

theorem mem_oCh' {y : EV B} : (Psi φ).symm y ∈ oCh M ↔ y ∈ Abs.Ch (fun j => φ (simpleRoot j)) := by
  rw [mem_oCh hφ, ContinuousLinearEquiv.apply_symm_apply]

theorem mem_cCh' {y : EV B} : (Psi φ).symm y ∈ cCh M ↔ y ∈ Abs.Cl (fun j => φ (simpleRoot j)) := by
  rw [mem_cCh hφ, ContinuousLinearEquiv.apply_symm_apply]

/-- the chamber data of the Coxeter group -/
theorem frame (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    Abs.Fr (fun j => φ (simpleRoot j)) (fun j => φ (ω j)) (fun u : PL cs => φ u.1.1) ((χ.order : ℝ) / 2) where
  dual j k h := by rw [hφ, hω k j, if_neg h]
  one j := by rw [hφ, hω j j, if_pos rfl]
  exp x := by
    obtain ⟨v, rfl⟩ := φ.surjective x
    simp only [hφ, ← map_smul, ← map_sum]
    congr 1
    rw [← sub_eq_zero]
    set d := ∑ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) v • ω j - v with hd
    have h1 : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot k) d = 0 := fun k => by
      rw [hd, map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single k]
      · rw [map_smul, hω k k, if_pos rfl, smul_eq_mul, mul_one]
      · intro j _ hj; rw [map_smul, hω j k, if_neg (Ne.symm hj), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    by_contra h0
    refine (F16.Glue.geometricForm_pos cs d h0).ne' ?_
    rw [F73.RootApi.form_eq_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [h1, mul_zero]
  nonneg u j := by
    rw [hφ, F73.RootApi.form_eq_sum, Finset.sum_eq_single j]
    · rw [hω j j, if_pos rfl, mul_one]; exact u.2 j
    · intro i _ hi; rw [hω j i, if_neg hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  simple j := ⟨simP cs j, rfl⟩
  tight x := by
    obtain ⟨v, rfl⟩ := φ.surjective x
    simp only [hφ, ← map_smul, ← map_sum]
    rw [trace_one cs hM χ v]

omit hφ in
/-- the gradient, as a vector of the model -/
noncomputable def gr (φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B) (p : (B → ℝ) → ℝ) (y : EV B) : EV B :=
  ∑ k, fderiv ℝ p ((Psi φ).symm y) ((Psi φ).symm (stdOrthonormalBasis ℝ (EV B) k)) • stdOrthonormalBasis ℝ (EV B) k

omit hφ in
theorem inner_gr (p : (B → ℝ) → ℝ) (y ξ : EV B) : ⟪gr φ p y, ξ⟫ = fderiv ℝ p ((Psi φ).symm y) ((Psi φ).symm ξ) := by
  have h := (stdOrthonormalBasis ℝ (EV B)).sum_repr' ξ
  conv_rhs => rw [← h]
  rw [gr, sum_inner, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left, map_smul, map_smul, smul_eq_mul, mul_comm]

/-- the conditions of `IsRSol` on the open chamber only -/
def IntSol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : (B → ℝ) → ℝ) : Prop := ∀ x ∈ oCh M,
  (DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (fderiv ℝ p) x) ∧
  (∀ ξ η, fderiv ℝ (fun w => fderiv ℝ p w η) x ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then prR M u.1 ξ * prR M u.1 η / prR M u.1 x * fderiv ℝ p x u.1 else 0) ∧
  fderiv ℝ p x x = (((χ.order : ℝ) + 2) / 2) * p x

theorem toE {χ : Bicolouring cs} {p : (B → ℝ) → ℝ} (H : IntSol cs χ p) :
    (∀ y ∈ Abs.Ch (fun j => φ (simpleRoot j)), HasFDerivAt (fun y => p ((Psi φ).symm y)) (innerSL ℝ (gr φ p y)) y) ∧
    Abs.Sys (fun j => φ (simpleRoot j)) (fun u : PL cs => φ u.1.1) 1 (gr φ p) ∧
    ∀ y ∈ Abs.Ch (fun j => φ (simpleRoot j)), ⟪gr φ p y, y⟫ = (1 + 1 * ((χ.order : ℝ) / 2)) * p ((Psi φ).symm y) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h := ((H _ ((mem_oCh' hφ).2 hy)).1.1.hasFDerivAt).comp y ((Psi φ).symm : EV B →L[ℝ] (B → ℝ)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun ξ => by rw [innerSL_apply_apply, inner_gr]; rfl)
  · obtain ⟨⟨-, h2⟩, h3, -⟩ := H _ ((mem_oCh' hφ).2 hy)
    let e := stdOrthonormalBasis ℝ (EV B)
    let D : Fin (Module.finrank ℝ (EV B)) → (EV B →L[ℝ] ℝ) := fun k => (fderiv ℝ (fun w => fderiv ℝ p w ((Psi φ).symm (e k))) ((Psi φ).symm y)).comp ((Psi φ).symm : EV B →L[ℝ] (B → ℝ))
    have hD : ∀ k, HasFDerivAt (fun y => fderiv ℝ p ((Psi φ).symm y) ((Psi φ).symm (e k))) (D k) y := fun k => by
      have h4 : DifferentiableAt ℝ (fun w => fderiv ℝ p w ((Psi φ).symm (e k))) ((Psi φ).symm y) := h2.clm_apply (differentiableAt_const _)
      exact h4.hasFDerivAt.comp y ((Psi φ).symm : EV B →L[ℝ] (B → ℝ)).hasFDerivAt
    have h5 : HasFDerivAt (gr φ p) (∑ k, (D k).smulRight (e k)) y := HasFDerivAt.fun_sum fun k _ => (hD k).smul_const (e k)
    refine h5.congr_fderiv (ContinuousLinearMap.ext fun ξ => Eq.symm ?_)
    rw [Abs.Om_apply, ContinuousLinearMap.sum_apply]
    have h6 : ∀ k, D k ξ = ∑ u : PL cs, (1 * (⟪φ u.1.1, gr φ p y⟫ / ⟪φ u.1.1, y⟫) * ⟪φ u.1.1, ξ⟫) * ⟪e k, φ u.1.1⟫ := fun k => by
      show fderiv ℝ (fun w => fderiv ℝ p w ((Psi φ).symm (e k))) ((Psi φ).symm y) ((Psi φ).symm ξ) = _
      rw [h3, sum_PL cs fun a => prR M a ((Psi φ).symm ξ) * prR M a ((Psi φ).symm (e k)) / prR M a ((Psi φ).symm y) * fderiv ℝ p ((Psi φ).symm y) a]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [inner_symm hφ, inner_symm hφ, inner_symm hφ, real_inner_comm (gr φ p y), inner_gr, Psi_symm, real_inner_comm (φ u.1.1) (e k)]; ring
    simp only [ContinuousLinearMap.smulRight_apply, h6, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc (1 * (⟪φ u.1.1, gr φ p y⟫ / ⟪φ u.1.1, y⟫) * ⟪φ u.1.1, ξ⟫) • φ u.1.1
        = (1 * (⟪φ u.1.1, gr φ p y⟫ / ⟪φ u.1.1, y⟫) * ⟪φ u.1.1, ξ⟫) • ∑ k, ⟪e k, φ u.1.1⟫ • e k := by rw [e.sum_repr']
      _ = _ := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  · rw [inner_gr, (H _ ((mem_oCh' hφ).2 hy)).2.2]; ring

omit hφ in
theorem IsRSol.int {χ : Bicolouring cs} {p : (B → ℝ) → ℝ} (H : IsRSol cs χ p) : IntSol cs χ p := fun x hx => ⟨H.diff x hx, H.sys x hx, H.euler x hx⟩

/-- a real solution is a flat pair in the model -/
theorem IsRSol.flat {χ : Bicolouring cs} {p : (B → ℝ) → ℝ} (H : IsRSol cs χ p) :
    Abs.Flat (fun j => φ (simpleRoot j)) (fun u : PL cs => φ u.1.1) 1 (1 + 1 * ((χ.order : ℝ) / 2)) (fun y => p ((Psi φ).symm y)) (gr φ p) := by
  obtain ⟨h1, h2, h3⟩ := toE cs hφ H.int
  exact ⟨H.cont.comp (Psi φ).symm.continuous.continuousOn fun y hy => (mem_cCh' hφ).2 hy, h1, h2, h3⟩

theorem isOpen_oCh : IsOpen (oCh M) := by
  have : oCh M = (Psi φ) ⁻¹' Abs.Ch (fun j => φ (simpleRoot j)) := Set.ext fun x => mem_oCh hφ
  rw [this]; exact Abs.isOpen_Ch.preimage (Psi φ).continuous

omit hφ in
/-- a solution on the open chamber keeps its properties under a change of the values outside -/
theorem IntSol.congr {χ : Bicolouring cs} {p q : (B → ℝ) → ℝ} (ho : IsOpen (oCh M)) (H : IntSol cs χ p) (h : ∀ x ∈ oCh M, q x = p x) : IntSol cs χ q := fun x hx => by
  have h1 : ∀ x ∈ oCh M, q =ᶠ[𝓝 x] p := fun x hx => by filter_upwards [ho.mem_nhds hx] with y hy using h y hy
  have h2 : ∀ x ∈ oCh M, fderiv ℝ q x = fderiv ℝ p x := fun x hx => (h1 x hx).fderiv_eq
  have h3 : fderiv ℝ q =ᶠ[𝓝 x] fderiv ℝ p := by filter_upwards [ho.mem_nhds hx] with y hy using h2 y hy
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := H x hx
  refine ⟨⟨(h1 x hx).differentiableAt_iff.2 e1, h3.differentiableAt_iff.2 e2⟩, fun ξ η => ?_, by rw [h2 x hx, h x hx]; exact e4⟩
  have h4 : (fun w => fderiv ℝ q w η) =ᶠ[𝓝 x] fun w => fderiv ℝ p w η := h3.mono fun y hy => by simp only [hy]
  rw [h4.fderiv_eq, h2 x hx]; exact e3 ξ η

/-- **a solution on the open chamber extends continuously to the closed chamber** -/
theorem IntSol.ext (hM : IsIrreducible M) {χ : Bicolouring cs} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p₀ : (B → ℝ) → ℝ} (H : IntSol cs χ p₀) :
    ∃ p, IsRSol cs χ p ∧ ∀ x ∈ oCh M, p x = p₀ x := by
  obtain ⟨h1, h2, h3⟩ := toE cs hφ H
  obtain ⟨P, hP, hP2⟩ := Abs.ext_flat (frame cs hφ hM χ hω) zero_le_one h1 h2 h3
  have h4 : ∀ x ∈ oCh M, P (Psi φ x) = p₀ x := fun x hx => by rw [hP2 _ ((mem_oCh hφ).1 hx), ContinuousLinearEquiv.symm_apply_apply]
  have h5 : IntSol cs χ (fun x => P (Psi φ x)) := H.congr cs (isOpen_oCh hφ) h4
  exact ⟨fun x => P (Psi φ x), ⟨hP.cont.comp (Psi φ).continuous.continuousOn fun x hx => (mem_cCh hφ).1 hx, fun x hx => (h5 x hx).1, fun x hx => (h5 x hx).2.1, fun x hx => (h5 x hx).2.2⟩, h4⟩

end Model

end OBEDGE

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace OBEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

/-- the inclusion `V → V_ℂ` as a real linear map -/
noncomputable def RC (B : Type) [Fintype B] : (B → ℝ) →L[ℝ] (B → ℂ) := ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem pr_re2c (u : B →₀ ℝ) (x : B → ℝ) : pr M u (re2c x) = ((prR M u x : ℝ) : ℂ) := by
  rw [CLFOLDOPP.pr_apply, prR_apply]; push_cast; rfl

/-- **the real part of a solution of `IsSol` is a solution on the open chamber** -/
theorem bridge {f : (B → ℂ) → ℂ} (hf : ∀ x ∈ oCh M, IsSol cs χ f (re2c x)) :
    IntSol cs χ (fun x => (f (re2c x)).re) ∧ ∀ x ∈ oCh M, ∀ η, fderiv ℝ (fun x => (f (re2c x)).re) x η = (fderiv ℂ f (re2c x) (re2c η)).re := by
  have key : ∀ x ∈ oCh M, ∀ᶠ y in 𝓝 x, ∀ η, fderiv ℝ (fun x => (f (re2c x)).re) y η = (fderiv ℂ f (re2c y) (re2c η)).re := fun x hx => by
    have h1 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f (RC B y) := ((RC B).continuous.tendsto x).eventually (hf x hx).1.eventually_analyticAt
    filter_upwards [h1] with y hy η
    have h2 : HasFDerivAt (fun x => (f (re2c x)).re) (Complex.reCLM.comp (((fderiv ℂ f (re2c y)).restrictScalars ℝ).comp (RC B))) y :=
      Complex.reCLM.hasFDerivAt.comp y ((hy.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y (RC B).hasFDerivAt)
    rw [h2.fderiv]; rfl
  refine ⟨fun x hx => ?_, fun x hx => (key x hx).self_of_nhds⟩
  obtain ⟨ha, he⟩ := hf x hx
  have hC : ContDiffAt ℝ 2 (fun x => (f (re2c x)).re) x := by
    have h1 : ContDiffAt ℂ 2 f (re2c x) := ha.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp x ((h1.restrict_scalars ℝ).comp x (RC B).contDiff.contDiffAt)
  refine ⟨⟨hC.differentiableAt (by norm_num), (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩, fun ξ η => ?_, ?_⟩
  · have h1 : (fun w => fderiv ℝ (fun x => (f (re2c x)).re) w η) =ᶠ[𝓝 x] fun w => (fderiv ℂ f (re2c w) (re2c η)).re := (key x hx).mono fun y hy => hy η
    have h2 : HasFDerivAt (fun w => (fderiv ℂ f (re2c w) (re2c η)).re) (Complex.reCLM.comp (((fderiv ℂ (fun z => fderiv ℂ f z (re2c η)) (re2c x)).restrictScalars ℝ).comp (RC B))) x := by
      have h3 : DifferentiableAt ℂ (fun z => fderiv ℂ f z (re2c η)) (re2c x) := ha.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
      exact Complex.reCLM.hasFDerivAt.comp x ((h3.hasFDerivAt.restrictScalars ℝ).comp x (RC B).hasFDerivAt)
    rw [h1.fderiv_eq, h2.fderiv]
    have h4 := he.self_of_nhds.1 (re2c ξ) (re2c η)
    show (fderiv ℂ (fun z => fderiv ℂ f z (re2c η)) (re2c x) (re2c ξ)).re = _
    rw [h4, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [pr_re2c, pr_re2c, pr_re2c, (key x hx).self_of_nhds, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.re_ofReal_mul]; rfl
    · rfl
  · rw [(key x hx).self_of_nhds, he.self_of_nhds.2]
    have : ((χ.order : ℂ) + 2) / 2 = ((((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]

variable {p q : (B → ℝ) → ℝ}

theorem IntSol.comb (ho : IsOpen (oCh M)) (H : IntSol cs χ p) (H' : IntSol cs χ q) (c d : ℝ) : IntSol cs χ (fun x => c * p x + d * q x) := fun x hx => by
  have h1 : ∀ x ∈ oCh M, fderiv ℝ (fun x => c * p x + d * q x) x = c • fderiv ℝ p x + d • fderiv ℝ q x := fun x hx =>
    (((H x hx).1.1.hasFDerivAt.const_mul c).add ((H' x hx).1.1.hasFDerivAt.const_mul d)).fderiv
  have h2 : fderiv ℝ (fun x => c * p x + d * q x) =ᶠ[𝓝 x] fun x => c • fderiv ℝ p x + d • fderiv ℝ q x := by filter_upwards [ho.mem_nhds hx] with y hy using h1 y hy
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := H x hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := H' x hx
  refine ⟨⟨(a1.const_mul c).add (b1.const_mul d), h2.differentiableAt_iff.2 ((a2.const_smul c).add (b2.const_smul d))⟩, fun ξ η => ?_, ?_⟩
  · have h3 : (fun w => fderiv ℝ (fun x => c * p x + d * q x) w η) =ᶠ[𝓝 x] fun w => c * fderiv ℝ p w η + d * fderiv ℝ q w η := h2.mono fun y hy => by simp only [hy]; rfl
    have h4 := ((a2.clm_apply (differentiableAt_const η)).hasFDerivAt.const_mul c).add ((b2.clm_apply (differentiableAt_const η)).hasFDerivAt.const_mul d)
    rw [h3.fderiv_eq]
    refine (DFunLike.congr_fun h4.fderiv ξ).trans ?_
    show c * fderiv ℝ (fun w => fderiv ℝ p w η) x ξ + d * fderiv ℝ (fun w => fderiv ℝ q w η) x ξ = _
    rw [a3, b3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, h1 x hx]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · show _ = _ * (c * fderiv ℝ p x u.1 + d * fderiv ℝ q x u.1); ring
    · ring
  · rw [h1 x hx]
    show c * fderiv ℝ p x x + d * fderiv ℝ q x x = _
    rw [a4, b4]; ring

theorem IsRSol.comb (ho : IsOpen (oCh M)) (H : IsRSol cs χ p) (H' : IsRSol cs χ q) (c d : ℝ) : IsRSol cs χ (fun x => c * p x + d * q x) := by
  have h := IntSol.comb cs ho (H.int cs) (H'.int cs) c d
  exact ⟨(H.cont.const_mul c).add (H'.cont.const_mul d), fun x hx => (h x hx).1, fun x hx => (h x hx).2.1, fun x hx => (h x hx).2.2⟩

theorem IsRSol.zero : IsRSol cs χ (fun _ => 0) where
  cont := continuousOn_const
  diff x _ := by
    have : fderiv ℝ (fun _ : B → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun x => fderiv_const_apply 0
    rw [this]; exact ⟨differentiableAt_const _, differentiableAt_const _⟩
  sys x _ ξ η := by simp
  euler x _ := by simp

theorem IsRSol.sum (ho : IsOpen (oCh M)) {P : B → (B → ℝ) → ℝ} (H : ∀ k, IsRSol cs χ (P k)) (c : B → ℝ) (s : Finset B) : IsRSol cs χ (fun x => ∑ k ∈ s, c k * P k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRSol.zero cs
  | insert k s hk ih =>
    have h := IsRSol.comb cs ho (H k) ih (c k) 1
    simp only [Finset.sum_insert hk]
    simpa only [one_mul] using h

end Bridge

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

variable {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hφ hM hω

theorem kpos : (0 : ℝ) < 1 + 1 * ((χ.order : ℝ) / 2) := by positivity

theorem hT (h : 2 ≤ Fintype.card B) : (1 : ℝ) < 1 * ((χ.order : ℝ) / 2) := by rw [one_mul]; exact order_gt cs hM χ h

theorem one_c {p : (B → ℝ) → ℝ} (H : IsRSol cs χ p) (h : ∀ i, p (ω i) ≤ 0) : ∀ x ∈ cCh M, p x ≤ 0 := fun x hx => by
  have h1 := Abs.edge_one one_pos rfl (kpos cs hφ hM hω) (hT cs hφ hM hω) (frame cs hφ hM χ hω) (H.flat cs hφ) (fun j => by rw [Psi_symm]; exact h j) (Psi φ x) ((mem_cCh hφ).1 hx)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h1

theorem two_c {p q : (B → ℝ) → ℝ} (H : IsRSol cs χ p) (H' : IsRSol cs χ q) (h : ∀ i, p (ω i) = q (ω i)) : ∀ x ∈ cCh M, p x = q x := fun x hx => by
  have h1 := Abs.edge_uniq one_pos rfl (kpos cs hφ hM hω) (hT cs hφ hM hω) (frame cs hφ hM χ hω) (H.flat cs hφ) (H'.flat cs hφ) (fun j => by rw [Psi_symm]; exact h j) (Psi φ x) ((mem_cCh hφ).1 hx)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h1

theorem three_c {p : (B → ℝ) → ℝ} (H : IsRSol cs χ p) {j : B} (h : ∀ i, p (ω i) = if i = j then 1 else 0) :
    (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → p x = 0) ∧ (∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < p x) ∧
    ∀ q, IsRSol cs χ q → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q x = 0) → ∀ x ∈ cCh M, q x = q (ω j) * p x := by
  obtain ⟨h1, h2, h3⟩ := Abs.edge_three one_pos rfl (kpos cs hφ hM hω) (hT cs hφ hM hω) (frame cs hφ hM χ hω) (H.flat cs hφ) (j := j)
    (by rw [Psi_symm, h j, if_pos rfl]) (fun k hk => by rw [Psi_symm, h k, if_neg hk])
  refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun q H' hq x hx => ?_⟩
  · have := h1 (Psi φ x) ((mem_cCh hφ).1 hx) (by rw [inner_Psi hφ]; exact h0)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  · have := h2 (Psi φ x) ((mem_cCh hφ).1 hx) (by rw [inner_Psi hφ]; exact h0)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  · have := h3 _ _ (H'.flat cs hφ) (fun y hy h0 => hq _ ((mem_cCh' hφ).2 hy) (by rw [inner_symm hφ]; exact h0)) (Psi φ x) ((mem_cCh hφ).1 hx)
    rwa [ContinuousLinearEquiv.symm_apply_apply, Psi_symm] at this

theorem two_e (hS : SolEx cs χ) (c : B → ℝ) : ∃ p, IsRSol cs χ p ∧ ∀ i, p (ω i) = c i := by
  obtain ⟨x₀, hx₀, hS⟩ := hS
  have ho := isOpen_oCh hφ
  have h1 : ∀ k : B, ∃ P, IsRSol cs χ P ∧ ∀ η, fderiv ℝ P x₀ η = η k := fun k => by
    obtain ⟨f, hf, hf0⟩ := hS (ContinuousLinearMap.proj k)
    obtain ⟨g1, g2⟩ := bridge cs (χ := χ) (f := f) fun x hx => hf _ fun j => by rw [pr_re2c, Complex.ofReal_re]; exact hx j
    obtain ⟨P, hP, hP2⟩ := g1.ext cs hφ hM hω
    refine ⟨P, hP, fun η => ?_⟩
    have e1 : P =ᶠ[𝓝 x₀] fun x => (f (re2c x)).re := by filter_upwards [ho.mem_nhds hx₀] with y hy using hP2 y hy
    rw [e1.fderiv_eq, g2 x₀ hx₀, hf0]; rfl
  choose P hP hP0 using h1
  let L : (B → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => ∑ k, (P k (ω i)) • LinearMap.proj k
  have hL : ∀ c i, L c i = ∑ k, c k * P k (ω i) := fun c i => by
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun d hd => ?_
    have h2 := IsRSol.sum cs ho hP d Finset.univ
    have h3 := two_c cs hφ hM hω h2 (IsRSol.zero cs) fun i => by rw [← hL, hd]; rfl
    have h4 : (fun x => ∑ k, d k * P k x) =ᶠ[𝓝 x₀] fun _ => 0 := by filter_upwards [ho.mem_nhds hx₀] with y hy using h3 y fun j => (hy j).le
    have h5 : HasFDerivAt (fun x => ∑ k, d k * P k x) (∑ k, d k • fderiv ℝ (P k) x₀) x₀ := HasFDerivAt.fun_sum fun k _ => ((hP k).diff x₀ hx₀).1.hasFDerivAt.const_mul (d k)
    have h6 : ∑ k, d k • fderiv ℝ (P k) x₀ = 0 := by rw [← h5.fderiv, h4.fderiv_eq, fderiv_const_apply]
    funext i
    have h7 := DFunLike.congr_fun h6 (Pi.single i 1)
    rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single i] at h7
    · rw [ContinuousLinearMap.smul_apply, hP0, Pi.single_eq_same, smul_eq_mul, mul_one] at h7; exact h7
    · intro k _ hk; rw [ContinuousLinearMap.smul_apply, hP0, Pi.single_eq_of_ne hk, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.1 hinj) c
  exact ⟨fun x => ∑ k, d k * P k x, IsRSol.sum cs ho hP d Finset.univ, fun i => (hL d i).symm.trans (congrFun hd i)⟩

end Final

theorem unitProof_EDGE : UNIT_EDGE := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨φ, hφ⟩ := ex_model cs
  refine ⟨fun v => ?_, fun Y P hP => ?_, fun f hf => ?_, fun p q H H' c d => IsRSol.comb cs (isOpen_oCh hφ) H H' c d, fun ω hω => ⟨fun p H h => one_c cs hφ hM hω H h, fun p q H H' h => two_c cs hφ hM hω H H' h, fun hS c => two_e cs hφ hM hω hS c,
    fun j p H h => three_c cs hφ hM hω H h⟩⟩
  · rw [sum_PL cs fun a => F16.CoxeterMatrix.geometricForm M a v • a]; exact trace_one cs hM χ v
  · rw [sum_PL cs fun a => F16.CoxeterMatrix.geometricForm M (P a) (P a)]; exact trace_two cs hM χ Y P hP
  · obtain ⟨ω, k, p, hω, -⟩ := CLHALF.ex_forget cs χ hM
    exact (bridge cs hf).1.ext cs hφ hM hω

end OBEDGE

end
