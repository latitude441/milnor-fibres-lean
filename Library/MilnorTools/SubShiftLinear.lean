/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AcyclicOfFinrank
public import Library.MilnorTools.ChiDSimple
public import Library.MilnorTools.TriZeroRight
public import Mathlib.Algebra.FiveLemma

@[expose] public section

/-!
# Hom spaces, perfect pairing and generation for the derived category of a Ginzburg algebra

HAND PROOF. `D` is the category of the modules with finite-dimensional cohomology over the Ginzburg algebra of a quiver without oriented circles, `S_i` is the resolution of the simple module `ℂ_i`, with one generator `x₀` in degree 0 and one generator `v_e` for each arrow `e` of the Ginzburg quiver that ends at `i`.
(1) A right linear map on `S_i` is determined by its values on the generators (`Sm_form`, `Sm_ext`). On a module on which the arrows act by 0, all products of two arrows and all boundaries go to 0 (`triv_d`, `Kf_d`). So each choice of values of the right degree gives a closed map `S_i → ℂ_j[m]`, and different closed maps are not homotopic (`Fc`, `Fc_surj`, `Hm_inj`, `Le`).
(2) The augmentation `S_j → ℂ_j` has an acyclic cone and `S_i` is projective for homotopies. So `Hom(S_i, S_j[m])` is the same space of values (`comp_bij`, `Lh`). Count the arrows by degree: the dimension is `δ_ij`, `#(j → i)`, `#(i → j)`, `δ_ij` for `m = 0, 1, 2, 3` and 0 for the other `m` (`ixf_bij`, `dim_So`).
(3) `nondeg_cl`: let `f : S_i → S_j[m]` be not homotopic to 0. One of its values on the generators is not 0 after the augmentation (`exists_val`). Compare the two sides of `d f = ± f d` at the generator of the loop `t_i`, where `d t_i = ∑ a a* - ∑ b* b` (`prod_formula'`). So the map `g : S_j[m] → ℂ_i[3]` with the value 1 at the dual generator and 0 at the others has `g(f(v_t)) ≠ 0` (`key_ne`). This is a check of the four degrees `m = 0, 1, 2, 3`.
(4) `ind_all`: a class of objects that contains the `S_i` and is closed under extensions and shifts is all of `D`. Use induction on the dimension of the cohomology. Shift the module so that its highest cohomology is in degree 0. There is a node `i`, last for the order of the quiver, at which this cohomology is not 0; it gives a map to `S_i` that is not 0 on it, and the cone has a smaller cohomology (`ind_step`).
(5) The conditions "all `Hom(E, F[m])` are finite-dimensional and almost all are 0" and "the pairing is perfect for all shifts of `E`" are closed under extensions (exact sequences and the five lemma: `PF.triR`, `PF.triL`, `ph_five`, `PP.tri`) and shifts. They hold for the `S_i` by (2) and (3), because `Hom(S_i, S_j[m])` and `Hom(S_j, S_i[3 - m])` have the same dimension (`nh_symm`, `ph_base`). So they hold for all objects (`pf_all`, `perf_So`).
(6) Each simple object at `i` is isomorphic to `S_i` (`iso_So`). So the statements hold for each family of simple objects (`k2`, `k3b`, `k4`); that their classes are a basis of `K₀` is `K0FREE.basis_D`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG SMCD

section Statement

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- The quiver on `B` has no oriented circle: each path from a node to itself has length 0. -/
def NoCirc : Prop := ∀ (i : B) (p : Quiver.Path i i), p.length = 0

/-- **K2**: there is a family `S` of simple objects, one at each node; two such families are isomorphic at each node; for each such family the classes `[S i]` are a basis of `K_0`, and each object is in `Up S m` for some `m`. (The text of SKEL.) -/
def K2 : Prop := (∃ S : B → DQ B, ∀ i, IsSimpleAt i (S i)) ∧ ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) →
  (∀ S' : B → DQ B, (∀ i, IsSimpleAt i (S' i)) → ∀ i, Nonempty (S i ≅ S' i)) ∧ (∃ b : Module.Basis B ℤ (K0 (DQ B)), ∀ i, b i = cls (S i)) ∧ ∀ E, ∃ m, Up S m E

/-- **K3 (b), the Hom spaces**: all Hom spaces are finite-dimensional; `Hom(E, F[m])` is 0 for all but finitely many `m`; `Hom(S i, S j[m])` has the dimension `δ_ij`, `#(j → i)`, `#(i → j)`, `δ_ij` for `m = 0, 1, 2, 3`, and 0 for the other `m`.
(The text of SKEL.) -/
def K3b : Prop := (∀ E F : DQ B, Module.Finite ℂ (E ⟶ F)) ∧ (∀ E F : DQ B, {m : ℤ | ∃ f : E ⟶ F⟦m⟧, f ≠ 0}.Finite) ∧
  ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (i j : B) (m : ℤ), Module.finrank ℂ (S i ⟶ (S j)⟦m⟧) =
    if m = 0 then (if i = j then 1 else 0) else if m = 1 then Fintype.card (j ⟶ i) else if m = 2 then Fintype.card (i ⟶ j) else if m = 3 then (if i = j then 1 else 0) else 0

/-- **K4, the perfect pairing**: for a simple object `S` and each `E` the composition `Hom(S, E) × Hom(E, S[3]) → Hom(S, S[3])` is not degenerate on the two sides. `Hom(S, S[3])` has dimension 1 and the spaces are finite-dimensional by K3 (b), so the pairing
is perfect. (The text of SKEL, with `KTWIST.Perf` written out.) -/
def K4 : Prop := ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∀ E : DQ B,
  (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦(3 : ℤ)⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦(3 : ℤ)⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

end Statement

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the arrow `a` of the Ginzburg quiver -/
abbrev ga {i j : Q} (a : i ⟶ j) : (show GinzburgQuiver Q from i) ⟶ (show GinzburgQuiver Q from j) := GinzburgHom.double (.inl a)

/-- the arrow `a*` of the Ginzburg quiver -/
abbrev gs {i j : Q} (a : i ⟶ j) : (show GinzburgQuiver Q from j) ⟶ (show GinzburgQuiver Q from i) := GinzburgHom.double (.inr a)

/-- the loop `t_i` of the Ginzburg quiver -/
abbrev gt (i : Q) : (show GinzburgQuiver Q from i) ⟶ (show GinzburgQuiver Q from i) := GinzburgHom.loop i

/-- `d t_v = ∑ a a* - ∑ b* b` -/
theorem d_loop_sum (v : Q) : dG Q (ofArrow (gt v)) = (∑ k : Q, ∑ a : (k ⟶ v), (ofArrow (ga a) : Gm Q) * ofArrow (gs a)) - ∑ k : Q, ∑ b : (v ⟶ k), (ofArrow (gs b) : Gm Q) * ofArrow (ga b) := by
  refine (d_loop v).trans ?_
  rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]; rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]; rfl

section Fun

variable {j : Q} {N : Mdl (gam Q)}

def Triv (N : Mdl (gam Q)) : Prop := ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k) (x : N), op (ofArrow e : Gm Q) • x = 0

variable (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N)

include hN

theorem triv_two (y : Gm Q) {j k j' k' : GinzburgQuiver Q} (e : j ⟶ k) (e' : j' ⟶ k') (x : N) : op (ofArrow e * ofArrow e' : Gm Q) • x = 0 := by
  rw [op_mul, mul_smul, hN]

theorem triv_sum {ι : Type} (s : Finset ι) (f : ι → Gm Q) (z : N) (h : ∀ i ∈ s, op (f i) • z = 0) : op (∑ i ∈ s, f i) • z = 0 := by
  rw [Finset.op_sum, Finset.sum_smul, Finset.sum_eq_zero h]

theorem triv_sub (x y : Gm Q) (z : N) (hx : op x • z = 0) (hy : op y • z = 0) : op (x - y) • z = 0 := by
  rw [MulOpposite.op_sub, sub_smul, hx, hy, sub_zero]

theorem triv_de (z : N) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), op (dG Q (ofArrow e)) • z = 0
  | _, _, .double a => (congrArg (fun x : Gm Q => op x • z) (d_double a)).trans (op0 N z)
  | _, _, .loop v => by
    refine (congrArg (fun x : Gm Q => op x • z) (d_loop_sum v)).trans ?_
    exact triv_sub hN _ _ _ (triv_sum hN _ _ _ fun k _ => triv_sum hN _ _ _ fun a _ => triv_two hN 0 _ _ _) (triv_sum hN _ _ _ fun k _ => triv_sum hN _ _ _ fun a _ => triv_two hN 0 _ _ _)

/-- each arrow acts by 0, so `d a` acts by 0 -/
theorem triv_d (x : Gm Q) (z : N) : op (dG Q x) • z = 0 := by
  induction x using induction_linear with
  | zero => rw [map_zero]; exact op0 N z
  | add x y hx hy => rw [map_add, MulOpposite.op_add, add_smul, hx, hy, add_zero]
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, op_smul, smul_assoc]
    obtain ⟨a, b, p⟩ := y
    suffices op (dG Q (ofPath ⟨a, b, p⟩)) • z = 0 by rw [this, smul_zero]
    cases p with
    | nil => rw [← vertexIdempotent_eq_ofPath, show dG Q (vertexIdempotent ℂ a) = 0 from d_ei (Q := Q) a]; exact op0 N z
    | cons p e =>
      rw [← ofArrow_mul_ofPath, (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e), MulOpposite.op_add, add_smul, op_mul, mul_smul, triv_de hN, smul_zero, zero_add,
        Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, op_smul, smul_assoc, op_mul, mul_smul, hN, smul_zero, smul_zero]

/-- the functional `L` with the values `n e` is 0 on the products of two arrows -/
theorem Kf_two {j k j' k' : GinzburgQuiver Q} (e : j ⟶ k) (e' : j' ⟶ k') : Kf n (ofArrow e * ofArrow e') = 0 := by
  rw [Kf_arrow, op_mul, mul_smul, hN]

theorem Kf_de : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), Kf n (dG Q (ofArrow e)) = 0
  | _, _, .double a => (congrArg (Kf n) (d_double a)).trans (map_zero _)
  | _, _, .loop v => by
    refine (congrArg (Kf n) (d_loop_sum v)).trans ?_
    rw [map_sub, map_sum, map_sum, Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    · rw [map_sum]; exact Finset.sum_eq_zero fun a _ => Kf_two hN n _ _
    · rw [map_sum]; exact Finset.sum_eq_zero fun a _ => Kf_two hN n _ _

/-- the functional is 0 on the boundaries -/
theorem Kf_d (x : Gm Q) : Kf n (dG Q x) = 0 := by
  induction x using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul]
    obtain ⟨a, b, p⟩ := y
    suffices Kf n (dG Q (ofPath ⟨a, b, p⟩)) = 0 by rw [this, smul_zero]
    cases p with
    | nil => rw [← vertexIdempotent_eq_ofPath, show dG Q (vertexIdempotent ℂ a) = 0 from d_ei (Q := Q) a, map_zero]
    | cons p e =>
      have h1 : dG Q (ofArrow e) ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) := by
        refine Submodule.span_mono ?_ (d_arrow_mem e)
        rintro _ ⟨j, k, e, rfl, -⟩; exact ⟨j, k, e, rfl⟩
      rw [← ofArrow_mul_ofPath, (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e), map_add, Kf_smul n h1, Kf_de hN, smul_zero, zero_add, Units.smul_def, map_zsmul, Kf_arrow,
        op_mul, mul_smul, triv_d hN, smul_zero]

end Fun

/-- the arrows of the Ginzburg quiver -/
abbrev Arr (Q : Type) [Quiver.{0} Q] := Σ j k : GinzburgQuiver Q, (j ⟶ k)

/-- the generator `v_e = (e_i e, 0)` of `S_i` -/
noncomputable def ve (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : Sm i := ((xe i e, 0) : Im i × Pm i)

theorem ve_zero (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (hk : k ≠ i) : ve i e = 0 := Prod.ext (Subtype.ext (arrow_l0 i e hk)) rfl

theorem ve_src (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : op (ei (Q := Q) j) • ve i e = ve i e :=
  Prod.ext (Subtype.ext ((mul_assoc _ _ _).trans (congrArg (ei i * ·) (arrow_r e)))) (smul_zero _)

theorem x0_src (i : Q) : op (ei i) • x0 i = x0 i := Prod.ext (smul_zero _) (Subtype.ext (ei_mul i))

theorem ve_mem (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : ve i e ∈ (Sm i).grading (ginzburgThreeDegree (Q := Q) e - 1) := by
  rw [cone_grading]
  refine ⟨?_, Submodule.zero_mem _⟩
  have := SetLike.mul_mem_graded (ei_mem i) (ofArrow_mem_gradeBy (k := ℂ) (ginzburgThreeDegree (Q := Q)) e)
  rw [zero_add] at this
  show ei i * ofArrow e ∈ Gr Q _
  rwa [sub_add_cancel]

theorem x0_mem (i : Q) : x0 i ∈ (Sm i).grading 0 := by
  rw [cone_grading]; exact ⟨Submodule.zero_mem _, ei_mem i⟩

theorem Sm_split (i : Q) (w : Im i) (u : Pm i) : (show Sm i from ((w, u) : Im i × Pm i)) = (show Sm i from ((w, 0) : Im i × Pm i)) + op u.1 • x0 i := by
  refine Prod.ext ?_ ?_
  · show w = w + op u.1 • 0
    rw [smul_zero, add_zero]
  · show u = 0 + op u.1 • _
    rw [zero_add]; exact Subtype.ext u.2.symm

/-- a right linear map on `S_i` is given by the values on the generators -/
theorem Sm_form (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) (w : Im i) (u : Pm i) :
    F ((w, u) : Im i × Pm i) = Kf (fun j k e => F (ve i e)) w.1 + op u.1 • F (x0 i) := by
  refine (congrArg F (Sm_split i w u)).trans ((map_add F _ _).trans ?_)
  rw [map_smul]
  congr 1
  let G : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N :=
    { toFun := fun x => Kf (fun j k e => F (ve i e)) x.1
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun c x => Kf_smul _ (IU_le i x.2) c.unop }
  refine sub_eq_zero.1 (I_ext i (F.comp (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)) - G) (T := Ar Q) ?_ w (IU_le i w.2))
  rintro _ ⟨j, k, e, rfl⟩
  refine ⟨(xe i e).2, ?_⟩
  show F (ve i e) - Kf _ (ei i * ofArrow e) = 0
  rw [sub_eq_zero]
  by_cases hk : k = i
  · rw [arrow_l i e hk]
    have h1 := Kf_arrow (fun j k e => F (ve i e)) e 1
    rw [mul_one, mul_one] at h1
    rw [h1, ← map_smul]; exact congrArg F (ve_src i e).symm
  · rw [ve_zero i e hk, arrow_l0 i e hk, map_zero, map_zero]

/-- a right linear map on `S_i` is determined by the values on the generators -/
theorem Sm_ext (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) (h0 : F (x0 i) = 0) (h1 : ∀ (j k : GinzburgQuiver Q) (e : j ⟶ k), F (ve i e) = 0) (x : Sm i) : F x = 0 := by
  obtain ⟨w, u⟩ := x
  refine (Sm_form i F w u).trans ?_
  have : (fun (j k : GinzburgQuiver Q) (e : j ⟶ k) => F (ve i e)) = fun _ _ _ => 0 := by funext j k e; exact h1 j k e
  rw [this, h0, smul_zero, add_zero]
  have h2 := Kf_smul (N := N) (fun _ _ _ => 0) (IU_le i w.2) 0
  refine I_ext i (F.comp (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i))) (T := Ar Q) ?_ w (IU_le i w.2) |>.symm.trans ?_ |>.symm
  · rintro _ ⟨j, k, e, rfl⟩
    exact ⟨(xe i e).2, h1 j k e⟩
  · refine (Sm_form i F w 0).trans ?_
    rw [this, h0, smul_zero, add_zero]

section Fc

variable (i j : Q) (m : ℤ)

/-- `ℂ_j[m]` -/
noncomputable abbrev Cj : Mdl (gam Q) := (Cs j).shift m

theorem cj_smul (c : Gm Q) (z : Cj j m) : op c • z = eps j c • z := rfl

theorem cj_triv : Triv (Cj j m) := fun k l e x => (cj_smul j m _ x).trans ((congrArg (· • x) (eps_arrow j e)).trans (zero_smul ℂ x))

theorem cj_d (z : Cj j m) : (Cj j m).differential z = 0 := (shift_differential_apply (Cs j) m z).trans (smul_zero _)

theorem cj_mem (z : Cj j m) {p : ℤ} (h : p + m = 0) : z ∈ (Cj j m).grading p := by
  rw [shift_grading, h]; exact Cgr_zero j z

theorem cj_ne {z : Cj j m} {p : ℤ} (h : p + m ≠ 0) (hz : z ∈ (Cj j m).grading p) : z = 0 := by
  rw [shift_grading] at hz; exact Cgr_ne j h hz

/-- the arrows that give maps `S_i → ℂ_j[m]` -/
def gd (t : Arr Q) : Prop := t.1 = j ∧ t.2.1 = i ∧ ginzburgThreeDegree (Q := Q) t.2.2 = 1 - m

/-- the values of a map `S_i → ℂ_j[m]` on the generators -/
abbrev Vl : Type := ({t : Arr Q // gd i j m t} → ℂ) × ({_u : Unit // i = j ∧ m = 0} → ℂ)

open Classical in
/-- the values on the arrows -/
noncomputable def Vn (v : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Cj j m := if h : gd i j m ⟨k, l, e⟩ then (v.1 ⟨_, h⟩ : ℂ) else (0 : ℂ)

open Classical in
/-- the value at `x_0` -/
noncomputable def V0 (v : Vl i j m) : Cj j m := if h : i = j ∧ m = 0 then (v.2 ⟨(), h⟩ : ℂ) else (0 : ℂ)

theorem Vn_pos (v : Vl i j m) {k l : GinzburgQuiver Q} {e : k ⟶ l} (h : gd i j m ⟨k, l, e⟩) : Vn i j m v k l e = (v.1 ⟨_, h⟩ : ℂ) := dite_eq_left h

theorem Vn_neg (v : Vl i j m) {k l : GinzburgQuiver Q} {e : k ⟶ l} (h : ¬ gd i j m ⟨k, l, e⟩) : Vn i j m v k l e = 0 := dite_eq_right h

theorem V0_pos (v : Vl i j m) (h : i = j ∧ m = 0) : V0 i j m v = (v.2 ⟨(), h⟩ : ℂ) := dite_eq_left h

theorem V0_neg (v : Vl i j m) (h : ¬ (i = j ∧ m = 0)) : V0 i j m v = 0 := dite_eq_right h

theorem Vn_mem (v : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Vn i j m v k l e ∈ (Cj j m).grading (ginzburgThreeDegree (Q := Q) e - 1) := by
  by_cases h : gd i j m ⟨k, l, e⟩
  · have := h.2.2
    exact cj_mem j m _ (by simp only at this; omega)
  · rw [Vn_neg i j m v h]; exact Submodule.zero_mem _

theorem V0_mem (v : Vl i j m) : V0 i j m v ∈ (Cj j m).grading 0 := by
  by_cases h : i = j ∧ m = 0
  · exact cj_mem j m _ (by omega)
  · rw [V0_neg i j m v h]; exact Submodule.zero_mem _

/-- the right linear map `S_i → ℂ_j[m]` with prescribed values on the generators: `(w, u) ↦ L(w) + y u` -/
noncomputable def FcL (v : Vl i j m) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Cj j m where
  toFun x := Kf (Vn i j m v) (x : Im i × Pm i).1.1 + op (x : Im i × Pm i).2.1 • V0 i j m v
  map_add' x x' := by
    show Kf _ ((x : Im i × Pm i).1.1 + (x' : Im i × Pm i).1.1) + op ((x : Im i × Pm i).2.1 + (x' : Im i × Pm i).2.1) • V0 i j m v = _
    rw [map_add, MulOpposite.op_add, add_smul]; abel
  map_smul' c x := by
    show Kf _ ((x : Im i × Pm i).1.1 * c.unop) + op ((x : Im i × Pm i).2.1 * c.unop) • V0 i j m v = c • _
    rw [Kf_smul _ (IU_le i (x : Im i × Pm i).1.2), op_mul, op_unop, mul_smul, ← smul_add]

theorem FcL_apply (v : Vl i j m) (w : Im i) (u : Pm i) : FcL i j m v ((w, u) : Im i × Pm i) = Kf (Vn i j m v) w.1 + op u.1 • V0 i j m v := rfl

/-- `ε_j` is 0 on `I_i` -/
theorem eps_I {x : Gm Q} (hx : x ∈ IU i) : eps j x = 0 := by
  by_cases h : j = i
  · rw [h]; exact hx.2
  · rw [← hx.1, map_mul, eps_ne h, zero_mul]

theorem FcL_d (v : Vl i j m) (x : Sm i) : FcL i j m v ((Sm i).differential x) = 0 := by
  obtain ⟨w, u⟩ := x
  rw [Sm_d, FcL_apply]
  show Kf _ (-dG Q w.1) + op ((closedHom (incl i) w).1 + dG Q u.1) • V0 i j m v = 0
  rw [map_neg, Kf_d (cj_triv j m), neg_zero, zero_add, incl_apply, MulOpposite.op_add, add_smul, triv_d (cj_triv j m), add_zero, cj_smul, eps_I i j w.2]
  exact zero_smul ℂ _

/-- the closed map `S_i → ℂ_j[m]` with prescribed values on the generators -/
noncomputable def Fc (v : Vl i j m) : Cl (Sm i) (Cj j m) :=
  closedHomOf (M := Sm i) (N := Cj j m) (FcL i j m v) (fun p x hx => by
    obtain ⟨w, u⟩ := x
    rw [cone_grading] at hx
    refine Submodule.add_mem _ ?_ ?_
    · have := Kf_mem (N := Cj j m) (Vn i j m v) (Vn_mem i j m v) (x := w.1) (p := p + 1) hx.1
      rwa [add_neg_cancel_right] at this
    · exact act_mem (Cj j m) (add_zero p) (show u.1 ∈ Gr Q p from hx.2) (V0_mem i j m v)) fun x => (cj_d j m _).trans (FcL_d i j m v x).symm

theorem Fc_apply (v : Vl i j m) (x : Sm i) : closedHom (Fc i j m v) x = FcL i j m v x := by
  unfold Fc; exact LinearMap.congr_fun (closedHom_closedHomOf (M := Sm i) (N := Cj j m) _ _ _) x

/-- the value at `v_e` -/
theorem Fc_ve (v : Vl i j m) {k l : GinzburgQuiver Q} (e : k ⟶ l) : closedHom (Fc i j m v) (ve i e) = Vn i j m v k l e := by
  rw [Fc_apply]
  refine (FcL_apply i j m v (xe i e) 0).trans ?_
  rw [show op ((0 : Pm i).1) • V0 i j m v = 0 from op0 _ _, add_zero]
  show Kf _ (ei i * ofArrow e) = _
  by_cases hl : l = i
  · rw [arrow_l i e hl]
    have h1 := Kf_arrow (Vn i j m v) e 1
    rw [mul_one, mul_one] at h1
    rw [h1]
    by_cases hk : k = j
    · refine (cj_smul j m _ _).trans ?_
      rw [show eps j (vertexIdempotent ℂ k) = 1 from hk ▸ eps_self (Q := Q) k]; exact one_smul ℂ _
    · have : Vn i j m v k l e = 0 := Vn_neg i j m v fun h => hk h.1
      rw [this, smul_zero]
  · have : Vn i j m v k l e = 0 := Vn_neg i j m v fun h => hl h.2.1
    rw [arrow_l0 i e hl, map_zero, this]

theorem Fc_x0 (v : Vl i j m) : closedHom (Fc i j m v) (x0 i) = V0 i j m v := by
  rw [Fc_apply]
  refine (FcL_apply i j m v 0 ⟨ei i, ei_mul i⟩).trans ?_
  show Kf _ 0 + _ = _
  rw [map_zero, zero_add, cj_smul]
  by_cases h : i = j
  · rw [show eps j (ei i) = 1 from h ▸ eps_self i]; exact one_smul ℂ _
  · have : V0 i j m v = 0 := V0_neg i j m v fun h' => h h'.1
    rw [this]; exact smul_zero _

/-- each closed map is one of these -/
theorem Fc_surj (f : Cl (Sm i) (Cj j m)) : ∃ v, Fc i j m v = f := by
  refine ⟨⟨fun t => (closedHom f (ve i t.1.2.2) : Cj j m), fun _ => (closedHom f (x0 i) : Cj j m)⟩, ?_⟩
  apply closedHom_ext
  intro x
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  refine Sm_ext i _ ?_ (fun k l e => ?_) x
  · rw [LinearMap.sub_apply, Fc_x0, sub_eq_zero]
    by_cases h : i = j ∧ m = 0
    · exact V0_pos i j m _ h
    · rw [V0_neg i j m _ h]; symm
      by_cases h1 : i = j
      · exact cj_ne j m (by rw [zero_add]; exact fun h2 => h ⟨h1, h2⟩) (closedHom_mem f (x0_mem i))
      · rw [← x0_src, map_smul, cj_smul, eps_ne (Ne.symm h1)]; exact zero_smul ℂ _
  · rw [LinearMap.sub_apply, Fc_ve, sub_eq_zero]
    by_cases h : gd i j m ⟨k, l, e⟩
    · exact Vn_pos i j m _ h
    · rw [Vn_neg i j m _ h]; symm
      by_cases hl : l = i
      · by_cases hk : k = j
        · refine cj_ne j m (fun h2 => h ⟨hk, hl, ?_⟩) (closedHom_mem f (ve_mem i e))
          show ginzburgThreeDegree (Q := Q) e = 1 - m
          omega
        · rw [← ve_src, map_smul, cj_smul, show eps j (ei (Q := Q) k) = 0 from eps_ne (Q := Q) (Ne.symm hk)]; exact zero_smul ℂ _
      · rw [ve_zero i e hl, map_zero]

/-- a right linear map `S_i → ℂ_j` is 0 on the boundaries -/
theorem K_d (K : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Cj j m) (x : Sm i) : K ((Sm i).differential x) = 0 := by
  obtain ⟨w, u⟩ := x
  rw [Sm_d]
  refine (Sm_form i K _ _).trans ?_
  show Kf _ (-dG Q w.1) + op ((closedHom (incl i) w).1 + dG Q u.1) • K (x0 i) = 0
  rw [map_neg, Kf_d (cj_triv j m), neg_zero, zero_add, incl_apply, MulOpposite.op_add, add_smul, triv_d (cj_triv j m), add_zero, cj_smul, eps_I i j w.2]
  exact zero_smul ℂ _

/-- a closed map `S_i → ℂ_j[m]` that is homotopic to 0 is 0 -/
theorem Hm_inj {f g : Cl (Sm i) (Cj j m)} (h : Hm f = Hm g) : f = g := by
  obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 h
  apply closedHom_ext
  intro x
  have h1 := hk x
  rw [cj_d, K_d, add_zero] at h1
  exact sub_eq_zero.1 h1

theorem Fc_inj {v v' : Vl i j m} (h : Fc i j m v = Fc i j m v') : v = v' := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · have h1 := congrArg (fun f => closedHom f (ve i t.1.2.2)) h
    simp only [Fc_ve] at h1
    exact (Vn_pos i j m v t.2).symm.trans (h1.trans (Vn_pos i j m v' t.2))
  · have h1 := congrArg (fun f => closedHom f (x0 i)) h
    simp only [Fc_x0] at h1
    exact (V0_pos i j m v t.2).symm.trans (h1.trans (V0_pos i j m v' t.2))

theorem Vn_add (v v' : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Vn i j m (v + v') k l e = Vn i j m v k l e + Vn i j m v' k l e := by
  by_cases h : gd i j m ⟨k, l, e⟩
  · rw [Vn_pos i j m _ h, Vn_pos i j m _ h, Vn_pos i j m _ h]; rfl
  · rw [Vn_neg i j m _ h, Vn_neg i j m _ h, Vn_neg i j m _ h, add_zero]

theorem V0_add (v v' : Vl i j m) : V0 i j m (v + v') = V0 i j m v + V0 i j m v' := by
  by_cases h : i = j ∧ m = 0
  · rw [V0_pos i j m _ h, V0_pos i j m _ h, V0_pos i j m _ h]; rfl
  · rw [V0_neg i j m _ h, V0_neg i j m _ h, V0_neg i j m _ h, add_zero]

theorem Vn_smul (c : ℂ) (v : Vl i j m) (k l : GinzburgQuiver Q) (e : k ⟶ l) : Vn i j m (c • v) k l e = c • Vn i j m v k l e := by
  by_cases h : gd i j m ⟨k, l, e⟩
  · rw [Vn_pos i j m _ h, Vn_pos i j m _ h]; rfl
  · rw [Vn_neg i j m _ h, Vn_neg i j m _ h, smul_zero]

theorem V0_smul (c : ℂ) (v : Vl i j m) : V0 i j m (c • v) = c • V0 i j m v := by
  by_cases h : i = j ∧ m = 0
  · rw [V0_pos i j m _ h, V0_pos i j m _ h]; rfl
  · rw [V0_neg i j m _ h, V0_neg i j m _ h, smul_zero]

theorem cl_ext {f g : Cl (Sm i) (Cj j m)} (h0 : closedHom f (x0 i) = closedHom g (x0 i)) (h1 : ∀ (k l : GinzburgQuiver Q) (e : k ⟶ l), closedHom f (ve i e) = closedHom g (ve i e)) : f = g := by
  apply closedHom_ext
  intro x
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  exact Sm_ext i _ (sub_eq_zero.2 h0) (fun k l e => sub_eq_zero.2 (h1 k l e)) x

/-- **the maps `S_i → ℂ_j[m]` of the homotopy category are given by the values on the generators** -/
noncomputable def Le : Vl i j m ≃ₗ[ℂ] (Hof (Sm i) ⟶ Hof (Cj j m)) :=
  LinearEquiv.ofBijective
    { toFun := fun v => Hm (Fc i j m v)
      map_add' := fun v v' => by
        have : Fc i j m (v + v') = Fc i j m v + Fc i j m v' := by
          refine cl_ext i j m ?_ fun k l e => ?_
          · rw [closedHom_add, LinearMap.add_apply, Fc_x0, Fc_x0, Fc_x0, V0_add]
          · rw [closedHom_add, LinearMap.add_apply, Fc_ve, Fc_ve, Fc_ve, Vn_add]
        rw [this]; exact (dgClosedToHomotopy ℂ).map_add
      map_smul' := fun c v => by
        have : Fc i j m (c • v) = c • Fc i j m v := by
          refine cl_ext i j m ?_ fun k l e => ?_
          · rw [closedHom_smul, LinearMap.smul_apply, Fc_x0, Fc_x0, V0_smul]
          · rw [closedHom_smul, LinearMap.smul_apply, Fc_ve, Fc_ve, Vn_smul]
        rw [this]; exact (dgClosedToHomotopy ℂ).map_smul _ _ }
    ⟨fun v v' h => Fc_inj i j m (Hm_inj i j m h), fun f => by
      obtain ⟨g, rfl⟩ := rep f
      obtain ⟨v, rfl⟩ := Fc_surj i j m g
      exact ⟨v, rfl⟩⟩

end Fc

end Quiver

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

/-- the inclusion of a full subcategory of a category with a linear shift: the shift is linear -/
theorem sub_shift_linear {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (P : ObjectProperty C) [P.IsStableUnderShift ℤ] (n : ℤ) :
    (shiftFunctor P.FullSubcategory n).Linear ℂ where
  map_smul {X Y} f r := by
    apply P.ι.map_injective
    have h1 : ∀ g : X ⟶ Y, P.ι.map (g⟦n⟧') = (P.ι.commShiftIso n).hom.app X ≫ (P.ι.map g)⟦n⟧' ≫ (P.ι.commShiftIso n).inv.app Y := fun g => by
      have := (P.ι.commShiftIso n).hom.naturality g
      simp only [Functor.comp_map] at this
      rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app]; exact (Category.comp_id _).symm
    rw [h1, Functor.map_smul, Functor.map_smul, Functor.map_smul, h1, Linear.smul_comp, Linear.comp_smul]

/-- **the shift functors of `D` are `ℂ`-linear** -/
instance dq_shift_linear (n : ℤ) : (shiftFunctor (D h) n).Linear ℂ := sub_shift_linear (FinCoh h ⊓ KProj h) n

/-- the maps of `D` to a shift are the maps of the homotopy category -/
noncomputable def dqHom (X Y : D h) (n : ℤ) : (X ⟶ Y⟦n⟧) ≃ₗ[ℂ] (X.obj ⟶ Y.obj⟦n⟧) :=
  (LinearEquiv.ofBijective ((FinCoh h ⊓ KProj h).ι.mapLinearMap ℂ (X := X) (Y := Y⟦n⟧)) ⟨(FinCoh h ⊓ KProj h).ι.map_injective, (FinCoh h ⊓ KProj h).ι.map_surjective⟩).trans
    (Linear.homCongr ℂ (Iso.refl _) (((FinCoh h ⊓ KProj h).ι.commShiftIso n).app Y))

theorem comp_bij {P M N : Mdl h} (hP : KProj h (Hof P)) (f : Cl M N) (hf : Acyclic h (Hof (cone f))) (m : ℤ) :
    Function.Bijective fun x : Hof P ⟶ (Hof M)⟦m⟧ => x ≫ (Hm f)⟦m⟧' := by
  have hh : (Acyclic h).trW ((Hm f)⟦m⟧') := (ObjectProperty.trW.mk (Acyclic h) (coneTriangle_distinguished f) hf).shift m
  rw [ObjectProperty.trW_iff'] at hh
  obtain ⟨Y₁, f', g, hT, hY₁⟩ := hh
  refine ⟨?_, fun α => ?_⟩
  · suffices ∀ (α : Hof P ⟶ (Hof M)⟦m⟧), α ≫ (Hm f)⟦m⟧' = 0 → α = 0 from fun α₁ α₂ hα => sub_eq_zero.1 (this (α₁ - α₂) (by rw [Preadditive.sub_comp]; exact sub_eq_zero.2 hα))
    intro α hα
    obtain ⟨β, rfl⟩ := Triangle.coyoneda_exact₂ _ hT α hα
    rw [hP β hY₁, zero_comp]
  · obtain ⟨β, rfl⟩ := Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ hT) α (hP _ ((Acyclic h).le_shift (1 : ℤ) _ hY₁))
    exact ⟨β, rfl⟩

/-- the same as a linear equivalence -/
noncomputable def compE {P M N : Mdl h} (hP : KProj h (Hof P)) (f : Cl M N) (hf : Acyclic h (Hof (cone f))) (m : ℤ) :
    (Hof P ⟶ (Hof M)⟦m⟧) ≃ₗ[ℂ] (Hof P ⟶ (Hof N)⟦m⟧) := LinearEquiv.ofBijective (Linear.rightComp ℂ _ ((Hm f)⟦m⟧')) (comp_bij hP f hf m)

end Gen

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the maps `S_i → S_j[m]` are given by the values on the generators, after the augmentation of `S_j` -/
noncomputable def Lh (i j : Q) (m : ℤ) : (Hof (Sm i) ⟶ (Hof (Sm j))⟦m⟧) ≃ₗ[ℂ] Vl i j m := (compE (kproj_S i) (aug j) (aug_acyclic j) m).trans (Le i j m).symm

/-- the generators of the maps `S_i → S_j[m]` in the nonzero degrees: the arrows `j → i` in degree 1, the arrows `i → j` in degree 2, the loop in degree 3 -/
def ixf (i j : Q) (m : ℤ) : ({_a : j ⟶ i // m = 1} ⊕ {_b : i ⟶ j // m = 2}) ⊕ {_u : Unit // i = j ∧ m = 3} → {t : Arr Q // gd i j m t}
  | .inl (.inl a) => ⟨⟨j, i, ga a.1⟩, rfl, rfl, by have := a.2; show ginzburgThreeDegree (ga a.1) = 1 - m; rw [ginzburgThreeDegree_double_inl]; omega⟩
  | .inl (.inr b) => ⟨⟨j, i, gs b.1⟩, rfl, rfl, by have := b.2; show ginzburgThreeDegree (gs b.1) = 1 - m; rw [ginzburgThreeDegree_double_inr]; omega⟩
  | .inr u => ⟨⟨i, i, gt i⟩, u.2.1, rfl, by have := u.2.2; show ginzburgThreeDegree (gt i) = 1 - m; rw [ginzburgThreeDegree_loop]; omega⟩

theorem ixf_bij (i j : Q) (m : ℤ) : Function.Bijective (ixf i j m) := by
  constructor
  · rintro ((⟨a, ha⟩ | ⟨b, hb⟩) | ⟨u, hu⟩) ((⟨a', ha'⟩ | ⟨b', hb'⟩) | ⟨u', hu'⟩) h
    all_goals try omega
    · have h1 : ga a = ga a' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)).2
      cases h1; rfl
    · have h1 : gs b = gs b' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)).2
      cases h1; rfl
    · rfl
  · rintro ⟨⟨k, l, e⟩, rfl, rfl, he⟩
    match k, l, e, he with
    | _, _, .double (.inl a), he => exact ⟨.inl (.inl ⟨a, by have : ginzburgThreeDegree (ga a) = 1 - m := he; rw [ginzburgThreeDegree_double_inl] at this; omega⟩), rfl⟩
    | _, _, .double (.inr a), he => exact ⟨.inl (.inr ⟨a, by have : ginzburgThreeDegree (gs a) = 1 - m := he; rw [ginzburgThreeDegree_double_inr] at this; omega⟩), rfl⟩
    | _, _, .loop v, he => exact ⟨.inr ⟨(), rfl, by have : ginzburgThreeDegree (gt v) = 1 - m := he; rw [ginzburgThreeDegree_loop] at this; omega⟩, rfl⟩

/-- the number of the generators of `Hom(S_i, S_j[m])`: `δ_ij`, `#(j → i)`, `#(i → j)`, `δ_ij` for `m = 0, 1, 2, 3` -/
def nh [DecidableEq Q] (i j : Q) (m : ℤ) : ℕ := (if m = 1 then Fintype.card (j ⟶ i) else 0) + (if m = 2 then Fintype.card (i ⟶ j) else 0) + if i = j ∧ (m = 0 ∨ m = 3) then 1 else 0

theorem fin_V (i j : Q) (m : ℤ) : Module.Finite ℂ (Vl i j m) ∧ ∀ [DecidableEq Q], Module.finrank ℂ (Vl i j m) = nh i j m := by
  classical
  have h1 : Fintype {t : Arr Q // gd i j m t} := Fintype.ofBijective _ (ixf_bij i j m)
  refine ⟨inferInstance, ?_⟩
  intro hd
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ← Fintype.card_of_bijective (ixf_bij i j m), Fintype.card_sum, Fintype.card_sum]
  unfold nh
  have h2 (X : Type) [Fintype X] (p : Prop) [Decidable p] [Fintype {_x : X // p}] : Fintype.card {_x : X // p} = if p then Fintype.card X else 0 := by
    split_ifs with hp
    · exact Fintype.card_congr ⟨Subtype.val, fun x => ⟨x, hp⟩, fun _ => rfl, fun _ => rfl⟩
    · exact Fintype.card_eq_zero_iff.2 ⟨fun x => hp x.2⟩
  rw [h2, h2, h2, h2, Fintype.card_unit]
  by_cases h3 : i = j <;> by_cases h4 : m = 0 <;> by_cases h5 : m = 3 <;> simp_all

theorem fin_S (i j : Q) (m : ℤ) : Module.Finite ℂ (Hof (Sm i) ⟶ (Hof (Sm j))⟦m⟧) := by
  have := (fin_V i j m).1
  exact Module.Finite.equiv (Lh i j m).symm

theorem dim_S [DecidableEq Q] (i j : Q) (m : ℤ) : Module.finrank ℂ (Hof (Sm i) ⟶ (Hof (Sm j))⟦m⟧) = nh i j m := (Lh i j m).finrank_eq.trans (fin_V i j m).2

theorem fin_So (i j : Q) (m : ℤ) : Module.Finite ℂ (So Q i ⟶ (So Q j)⟦m⟧) := by
  have : Module.Finite ℂ ((So Q i).obj ⟶ (So Q j).obj⟦m⟧) := fin_S i j m
  exact Module.Finite.equiv (dqHom (So Q i) (So Q j) m).symm

/-- **the dimensions of the spaces `Hom(S_i, S_j[m])`** -/
theorem dim_So [DecidableEq Q] (i j : Q) (m : ℤ) : Module.finrank ℂ (So Q i ⟶ (So Q j)⟦m⟧) = nh i j m := (dqHom (So Q i) (So Q j) m).finrank_eq.trans (dim_S i j m)

end Quiver

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem form_d (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) (w : Im i) (u : Pm i) :
    F ((Sm i).differential ((w, u) : Im i × Pm i)) = op (w.1 + dG Q u.1) • F (x0 i) - Kf (fun j k e => F (ve i e)) (dG Q w.1) := by
  rw [Sm_d]
  refine (Sm_form i F _ _).trans ?_
  show Kf _ (-dG Q w.1) + op ((closedHom (incl i) w).1 + dG Q u.1) • F (x0 i) = _
  rw [map_neg, incl_apply, neg_add_eq_sub]

/-- the value of a right linear map at `d v_e` -/
theorem form_de (i : Q) {N : Mdl (gam Q)} (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] N) {k l : GinzburgQuiver Q} (e : k ⟶ l) (hl : l = i) :
    F ((Sm i).differential (ve i e)) = op (ofArrow e : Gm Q) • F (x0 i) - Kf (fun j k e => F (ve i e)) (dG Q (ofArrow e)) := by
  have h1 := form_d i F (xe i e) 0
  have h2 : (xe i e).1 = ofArrow e := arrow_l i e hl
  rw [h2] at h1
  have h3 : (ofArrow e : Gm Q) + dG Q ((0 : Pm i).1) = ofArrow e := (congrArg (_ + ·) (map_zero (dG Q))).trans (add_zero _)
  rw [h3] at h1
  exact h1

theorem Kf_pair {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) {k l k' : GinzburgQuiver Q} (e : k ⟶ l) (e' : k' ⟶ k) : Kf n (ofArrow e * ofArrow e') = op (ofArrow e' : Gm Q) • n k l e := by
  rw [Kf_arrow]
  exact congrArg (fun x : Gm Q => op x • n k l e) (arrow_l (Q := Q) k e' rfl)

/-- the value of a right linear map at `d v_t`, for the loop `t = t_i` -/
theorem Kf_dt (i : Q) {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) :
    Kf n (dG Q (ofArrow (gt i))) = ((∑ k : Q, ∑ a : (k ⟶ i), op (ofArrow (gs a) : Gm Q) • n _ _ (ga a)) - ∑ k : Q, ∑ b : (i ⟶ k), op (ofArrow (ga b) : Gm Q) • n _ _ (gs b)) := by
  rw [d_loop_sum, map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Kf_pair n (ga a) (gs a)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Kf_pair n (gs a) (ga a)

theorem Kf_right {N : Mdl (gam Q)} (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (u : Gm Q) {k l : Q} (e : (show GinzburgQuiver Q from k) ⟶ (show GinzburgQuiver Q from l)) :
    Kf n (u * ofArrow e) = eps l u • Kf n (ofArrow e) := by
  have h1 : u = (u - ∑ j : Q, eps j u • ei j) + ∑ j : Q, eps j u • ei j := by abel
  conv_lhs => rw [h1]
  rw [add_mul, map_add, Kf_smul n (gen u), hN, zero_add, Finset.sum_mul, map_sum, Finset.sum_eq_single l (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [smul_mul_assoc, map_smul, arrow_l l e rfl]
  · rw [smul_mul_assoc, map_smul, arrow_l0 j e (Ne.symm hj), map_zero, smul_zero]

variable (i j : Q) (m : ℤ)

/-- a functional on the second component of `S_j` -/
noncomputable def Psi {N : Mdl (gam Q)} (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) : Sm j →+ N where
  toFun x := Kf n (x : Im j × Pm j).2.1
  map_zero' := map_zero _
  map_add' x y := map_add (Kf n) _ _

theorem Psi_smul {N : Mdl (gam Q)} (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) {k l : Q} (e : (show GinzburgQuiver Q from k) ⟶ (show GinzburgQuiver Q from l)) (x : Sm j) :
    Psi j n (op (ofArrow e : Gm Q) • x) = eps l (x : Im j × Pm j).2.1 • Kf n (ofArrow e) := Kf_right hN n _ e

theorem Psi_d {N : Mdl (gam Q)} (hN : Triv N) (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) (x : Sm j) : Psi j n ((Sm j).differential x) = Kf n (x : Im j × Pm j).1.1 := by
  obtain ⟨w, u⟩ := x
  refine (congrArg (Psi j n) (Sm_d j w u)).trans ?_
  show Kf n ((closedHom (incl j) w).1 + dG Q u.1) = Kf n w.1
  rw [map_add, Kf_d hN, add_zero, incl_apply]

/-- a right linear map `S_i → S_j` that is `±` compatible with the differentials -/
theorem prod_formula' (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm j) (hF : ∀ x, m.negOnePow • (Sm j).differential (F x) = F ((Sm i).differential x)) {N : Mdl (gam Q)} (hN : Triv N)
    (n : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N) :
    m.negOnePow • Kf n (F (ve i (gt i)) : Im j × Pm j).1.1 = eps i (F (x0 i) : Im j × Pm j).2.1 • Kf n (ofArrow (gt i))
      - ((∑ k : Q, ∑ a : (k ⟶ i), eps k (F (ve i (ga a)) : Im j × Pm j).2.1 • Kf n (ofArrow (gs a)))
        - ∑ k : Q, ∑ b : (i ⟶ k), eps k (F (ve i (gs b)) : Im j × Pm j).2.1 • Kf n (ofArrow (ga b))) := by
  have h2 := congrArg (Psi j n) ((hF (ve i (gt i))).trans (form_de i F (gt i) rfl))
  rw [Kf_dt, Units.smul_def, map_zsmul, Psi_d j hN, map_sub, map_sub, map_sum, map_sum, Psi_smul j hN n (gt i)] at h2
  refine (Units.smul_def _ _).trans (h2.trans ?_)
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Psi_smul j hN n (gs a) _
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => Psi_smul j hN n (ga a) _

theorem Kf_Vn (v : Vl i j m) {k l : GinzburgQuiver Q} (e : k ⟶ l) : Kf (Vn i j m v) (ofArrow e) = Vn i j m v k l e := by
  have h1 := Kf_arrow (Vn i j m v) e 1
  rw [mul_one, mul_one] at h1
  rw [h1]
  by_cases hk : k = j
  · refine (cj_smul j m _ _).trans ?_
    rw [show eps j (vertexIdempotent ℂ k) = 1 from hk ▸ eps_self (Q := Q) k]; exact one_smul ℂ _
  · have : Vn i j m v k l e = 0 := Vn_neg i j m v fun h => hk h.1
    rw [this, smul_zero]

open Classical in
/-- the values 1 at the arrow `t₀` and 0 at the other generators -/
noncomputable def sgl (t₀ : Arr Q) : Vl i j m := (fun t => if t.1 = t₀ then 1 else 0, 0)

theorem sgl_eq {t₀ : Arr Q} (h0 : gd i j m t₀) : Vn i j m (sgl i j m t₀) t₀.1 t₀.2.1 t₀.2.2 = (1 : ℂ) := (Vn_pos i j m _ h0).trans (ite_eq_left rfl)

theorem sgl_ne {t₀ : Arr Q} {k l : GinzburgQuiver Q} {e : k ⟶ l} (h : (⟨k, l, e⟩ : Arr Q) ≠ t₀) : Vn i j m (sgl i j m t₀) k l e = 0 := by
  by_cases h1 : gd i j m ⟨k, l, e⟩
  · exact (Vn_pos i j m _ h1).trans (ite_eq_right h)
  · exact Vn_neg i j m _ h1

theorem sgl_0 (t₀ : Arr Q) : V0 i j m (sgl i j m t₀) = 0 := by
  by_cases h1 : i = j ∧ m = 0
  · exact V0_pos i j m _ h1
  · exact V0_neg i j m _ h1

/-- a functional on `S_j` as a closed map `S_j[m] → ℂ_i[3]` -/
noncomputable def Gs (v : Vl j i (3 - m)) : Cl ((Sm j).shift m) (Cj i 3) :=
  closedHomOf (M := (Sm j).shift m) (N := Cj i 3) (FcL j i (3 - m) v) (fun p x hx => by
    rw [shift_grading] at hx ⊢
    have h1 : FcL j i (3 - m) v x ∈ (Cj i (3 - m)).grading (p + m) := by
      rw [← Fc_apply]; exact closedHom_mem (Fc j i (3 - m) v) (show (show Sm j from x) ∈ (Sm j).grading (p + m) from hx)
    rw [shift_grading, add_assoc, add_sub_cancel] at h1
    exact h1) fun x => by
    refine (cj_d i 3 _).trans ?_
    refine Eq.symm ((congrArg (FcL j i (3 - m) v) (shift_differential_apply (Sm j) m x)).trans ?_)
    rw [Units.smul_def, map_zsmul, FcL_d, smul_zero]

theorem Gs_apply (v : Vl j i (3 - m)) (x : Sm j) : closedHom (Gs i j m v) x = Kf (Vn j i (3 - m) v) (x : Im j × Pm j).1.1 + op (x : Im j × Pm j).2.1 • V0 j i (3 - m) v := by
  unfold Gs; exact LinearMap.congr_fun (closedHom_closedHomOf (M := (Sm j).shift m) (N := Cj i 3) _ _ _) x

/-- `S_j[m] → ℂ_j[m]` -/
noncomputable def augs : Cl ((Sm j).shift m) (Cj j m) := (closedShiftFunctor m).map (aug j)

theorem augs_apply (x : Sm j) : closedHom (augs j m) x = (eps j (x : Im j × Pm j).2.1 : ℂ) :=
  (LinearMap.congr_fun (closedHom_closedShiftFunctor_map m (aug j)) x).trans (aug_apply j x)

theorem Hm_augs : Hm (augs j m) = (Hm (aug j))⟦m⟧' := (homotopyShiftFunctor_map_quotient m (aug j)).symm

/-- the arrows of different types are different -/
theorem ga_inj {i j : Q} {a a' : i ⟶ j} (h : (⟨i, j, ga a⟩ : Arr Q) = ⟨i, j, ga a'⟩) : a = a' := by
  have h1 : ga a = ga a' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  cases h1; rfl

theorem gs_inj {i j : Q} {a a' : i ⟶ j} (h : (⟨j, i, gs a⟩ : Arr Q) = ⟨j, i, gs a'⟩) : a = a' := by
  have h1 : gs a = gs a' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  cases h1; rfl

theorem deg_ne {t t' : Arr Q} (h : ginzburgThreeDegree (Q := Q) t.2.2 ≠ ginzburgThreeDegree (Q := Q) t'.2.2) : t ≠ t' := fun e => h (e ▸ rfl)

theorem dga {i j : Q} (a : i ⟶ j) : ginzburgThreeDegree (Q := Q) (ga a) = 0 := ginzburgThreeDegree_double_inl a

theorem dgs {i j : Q} (a : i ⟶ j) : ginzburgThreeDegree (Q := Q) (gs a) = -1 := ginzburgThreeDegree_double_inr a

theorem dgt (i : Q) : ginzburgThreeDegree (Q := Q) (gt i) = -2 := ginzburgThreeDegree_loop i

end Quiver

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the values of `f` on the generators, after the augmentation, do not all vanish if `f` is not homotopic to 0 -/
theorem exists_val {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (hf : Hm f ≠ 0) (F : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm j) (hF : ∀ x, F x = closedHom f x) :
    (i = j ∧ m = 0 ∧ eps j (F (x0 i) : Im j × Pm j).2.1 ≠ 0) ∨ (∃ a : j ⟶ i, m = 1 ∧ eps j (F (ve i (ga a)) : Im j × Pm j).2.1 ≠ 0) ∨
      (∃ b : i ⟶ j, m = 2 ∧ eps j (F (ve i (gs b)) : Im j × Pm j).2.1 ≠ 0) ∨ (i = j ∧ m = 3 ∧ eps j (F (ve i (gt i)) : Im j × Pm j).2.1 ≠ 0) := by
  have h1 : Hm (f ≫ augs j m) ≠ 0 := fun h => hf ((comp_bij (kproj_S i) (aug j) (aug_acyclic j) m).1 (by
    show Hm f ≫ (Hm (aug j))⟦m⟧' = 0 ≫ (Hm (aug j))⟦m⟧'
    rw [zero_comp, ← Hm_augs]; exact ((dgClosedToHomotopy ℂ).map_comp _ _).symm.trans h))
  obtain ⟨w, hw⟩ := Fc_surj i j m (f ≫ augs j m)
  have hv : ∀ x, closedHom (Fc i j m w) x = (eps j (F x : Im j × Pm j).2.1 : ℂ) := fun x => by
    rw [hw, closedHom_comp, LinearMap.comp_apply, ← hF, augs_apply]
  have h2 : closedHom (Fc i j m w) (x0 i) ≠ 0 ∨ ∃ (k l : GinzburgQuiver Q) (e : k ⟶ l), closedHom (Fc i j m w) (ve i e) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h3 : Fc i j m w = 0 := cl_ext i j m (by rw [hc.1, closedHom_zero]; rfl) fun k l e => by rw [hc.2, closedHom_zero]; rfl
    exact h1 (by rw [← hw, h3]; exact (dgClosedToHomotopy ℂ).map_zero _ _)
  rcases h2 with h2 | ⟨k, l, e, h2⟩
  · have h3 : i = j ∧ m = 0 := by
      by_contra h; exact h2 ((Fc_x0 i j m w).trans (V0_neg i j m w h))
    exact .inl ⟨h3.1, h3.2, fun h => h2 ((hv _).trans h)⟩
  · have h3 : gd i j m ⟨k, l, e⟩ := by
      by_contra h; exact h2 ((Fc_ve i j m w e).trans (Vn_neg i j m w h))
    obtain ⟨y, hy⟩ := (ixf_bij i j m).2 ⟨_, h3⟩
    match y, hy with
    | .inl (.inl a), hy =>
      cases congrArg Subtype.val hy
      exact .inr (.inl ⟨a.1, a.2, fun h => h2 ((hv _).trans h)⟩)
    | .inl (.inr b), hy =>
      cases congrArg Subtype.val hy
      exact .inr (.inr (.inl ⟨b.1, b.2, fun h => h2 ((hv _).trans h)⟩))
    | .inr u, hy =>
      cases congrArg Subtype.val hy
      exact .inr (.inr (.inr ⟨u.2.1, u.2.2, fun h => h2 ((hv _).trans h)⟩))

/-- the underlying right linear map of a closed map to a shift -/
noncomputable def ul {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm j := (show Sm i →ₗ[(Gm Q)ᵐᵒᵖ] ((Sm j).shift m) from closedHom f)

theorem ul_d {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (x : Sm i) : m.negOnePow • (Sm j).differential (ul f x) = ul f ((Sm i).differential x) :=
  (shift_differential_apply (Sm j) m (closedHom f x)).symm.trans (differential_closedHom f x)

theorem key_ne {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (v : Vl j i (3 - m)) (hv : V0 j i (3 - m) v = 0)
    (h : (eps i (ul f (x0 i) : Im j × Pm j).2.1 • Vn j i (3 - m) v _ _ (gt i)
      - ((∑ k : Q, ∑ a : (k ⟶ i), eps k (ul f (ve i (ga a)) : Im j × Pm j).2.1 • Vn j i (3 - m) v _ _ (gs a))
        - ∑ k : Q, ∑ b : (i ⟶ k), eps k (ul f (ve i (gs b)) : Im j × Pm j).2.1 • Vn j i (3 - m) v _ _ (ga b)) : Cj i (3 - m)) ≠ 0) :
    closedHom (Gs i j m v) (closedHom f (ve i (gt i))) ≠ 0 := by
  have h1 := prod_formula' i j m (ul f) (ul_d f) (cj_triv i (3 - m)) (Vn j i (3 - m) v)
  simp only [Kf_Vn] at h1
  rw [← h1] at h
  intro h0
  have h2 : Kf (Vn j i (3 - m) v) (ul f (ve i (gt i)) : Im j × Pm j).1.1 = 0 := by
    refine Eq.trans ?_ ((Gs_apply i j m v (ul f (ve i (gt i)))).symm.trans h0)
    rw [hv, smul_zero, add_zero]
  exact h (by rw [h2, smul_zero])

/-- **the product is not 0** (step 2 of the plan): for each closed map `f : S_i → S_j[m]` that is not homotopic to 0 there is a closed map `g : S_j[m] → ℂ_i[3]` with `g(f(v_t)) ≠ 0` -/
theorem nondeg_cl {i j : Q} {m : ℤ} (f : Cl (Sm i) ((Sm j).shift m)) (hf : Hm f ≠ 0) : ∃ g : Cl ((Sm j).shift m) (Cj i 3), closedHom g (closedHom f (ve i (gt i))) ≠ 0 := by
  classical
  rcases exists_val f hf (ul f) fun _ => rfl with ⟨rfl, rfl, h⟩ | ⟨a, rfl, h⟩ | ⟨b, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · refine ⟨_, key_ne f (sgl i i (3 - 0) ⟨i, i, gt i⟩) (sgl_0 _ _ _ _) ?_⟩
    have h1 : Vn i i (3 - 0) (sgl i i (3 - 0) ⟨i, i, gt i⟩) _ _ (gt i) = (1 : ℂ) := sgl_eq i i (3 - 0) (t₀ := ⟨i, i, gt i⟩) ⟨rfl, rfl, dgt i⟩
    rw [h1, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_]
    · exact fun h0 => h (by simp only [sub_zero] at h0; exact (mul_one _).symm.trans h0)
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dga, dgt]; decide)), smul_zero]
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dgs, dgt]; decide)), smul_zero]
  · refine ⟨_, key_ne f (sgl j i (3 - 1) ⟨i, j, gs a⟩) (sgl_0 _ _ _ _) ?_⟩
    have h1 : Vn j i (3 - 1) (sgl j i (3 - 1) ⟨i, j, gs a⟩) _ _ (gs a) = (1 : ℂ) := sgl_eq j i (3 - 1) (t₀ := ⟨i, j, gs a⟩) ⟨rfl, rfl, dgs a⟩
    have h2 : Vn j i (3 - 1) (sgl j i (3 - 1) ⟨i, j, gs a⟩) _ _ (gt i) = 0 := sgl_ne _ _ _ (deg_ne (by rw [dgs, dgt]; decide))
    rw [h2, Finset.sum_eq_single j (fun k _ hk => Finset.sum_eq_zero fun a' _ => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single a (fun a' _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h), h1, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_]
    · exact fun h0 => h (by rw [smul_zero, sub_zero, zero_sub, neg_eq_zero] at h0; exact (mul_one _).symm.trans h0)
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dga, dgs]; decide)), smul_zero]
    · rw [sgl_ne _ _ _ (fun h => ha (gs_inj h)), smul_zero]
    · rw [sgl_ne _ _ _ (fun h => hk (congrArg (fun t : Arr Q => t.2.1) h)), smul_zero]
  · refine ⟨_, key_ne f (sgl j i (3 - 2) ⟨i, j, ga b⟩) (sgl_0 _ _ _ _) ?_⟩
    have h1 : Vn j i (3 - 2) (sgl j i (3 - 2) ⟨i, j, ga b⟩) _ _ (ga b) = (1 : ℂ) := sgl_eq j i (3 - 2) (t₀ := ⟨i, j, ga b⟩) ⟨rfl, rfl, dga b⟩
    have h2 : Vn j i (3 - 2) (sgl j i (3 - 2) ⟨i, j, ga b⟩) _ _ (gt i) = 0 := sgl_ne _ _ _ (deg_ne (by rw [dga, dgt]; decide))
    rw [h2, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_single j (fun k _ hk => Finset.sum_eq_zero fun a' _ => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single b (fun a' _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h), h1]
    · exact fun h0 => h (by rw [smul_zero, zero_sub, zero_sub, neg_neg] at h0; exact (mul_one _).symm.trans h0)
    · rw [sgl_ne _ _ _ (fun h => ha (ga_inj h)), smul_zero]
    · rw [sgl_ne _ _ _ (fun h => hk (congrArg (fun t : Arr Q => t.2.1) h)), smul_zero]
    · rw [sgl_ne _ _ _ (deg_ne (by rw [dgs, dga]; decide)), smul_zero]
  · refine ⟨augs i 3, fun h0 => h ((augs_apply i 3 _).symm.trans h0)⟩

end Quiver

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- `Hom(A, D[a]) = Hom(A[n], D[a+n])` -/
noncomputable def shL (A D : C) {a n b : ℤ} (h : a + n = b) : (A ⟶ D⟦a⟧) ≃ₗ[ℂ] (A⟦n⟧ ⟶ D⟦b⟧) :=
  (LinearEquiv.ofBijective ((shiftFunctor C n).mapLinearMap ℂ (X := A) (Y := D⟦a⟧)) ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩).trans
    (Linear.homCongr ℂ (Iso.refl _) ((shiftFunctorAdd' C a n b h).app D).symm)

theorem fin_exact {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] (f : V₁ →ₗ[ℂ] V₂) (g : V₂ →ₗ[ℂ] V₃)
    (h : ∀ x, g x = 0 → ∃ y, f y = x) [Module.Finite ℂ V₁] [Module.Finite ℂ V₃] : Module.Finite ℂ V₂ := by
  have h1 : Module.Finite ℂ (LinearMap.ker g) := by
    let f' : (LinearMap.ker g).comap f →ₗ[ℂ] LinearMap.ker g := f.restrict fun x hx => hx
    exact Module.Finite.of_surjective f' fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := h x hx
      exact ⟨⟨y, hx⟩, rfl⟩
  have h2 : Module.Finite ℂ (V₂ ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- the Hom spaces `Hom(E, F[m])` are finite-dimensional, and 0 for all but finitely many `m` -/
def PF (E F : C) : Prop := (∀ m : ℤ, Module.Finite ℂ (E ⟶ F⟦m⟧)) ∧ {m : ℤ | ∃ f : E ⟶ F⟦m⟧, f ≠ 0}.Finite

theorem PF.triR {E A F D : C} (t : Tri A F D) (h1 : PF E A) (h2 : PF E D) : PF E F := by
  refine ⟨fun m => ?_, (h1.2.union h2.2).subset fun m hm => ?_⟩
  · obtain ⟨f, g, h, H⟩ := t.shift m
    have := h1.1 m
    have := h2.1 m
    exact fin_exact (Linear.rightComp ℂ E f) (Linear.rightComp ℂ E g) fun x hx => by
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ H x hx
      exact ⟨y, hy.symm⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hc
    obtain ⟨f, hf⟩ := hm
    exact hf ((t.shift m).hzR hc.1 hc.2 f)

theorem PF.triL {F A E D : C} (t : Tri A E D) (h1 : PF A F) (h2 : PF D F) : PF E F := by
  refine ⟨fun m => ?_, (h1.2.union h2.2).subset fun m hm => ?_⟩
  · obtain ⟨f, g, h, H⟩ := t
    have := h1.1 m
    have := h2.1 m
    exact fin_exact (Linear.leftComp ℂ (F⟦m⟧) g) (Linear.leftComp ℂ (F⟦m⟧) f) fun x hx => by
      obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ H x hx
      exact ⟨y, hy.symm⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hc
    obtain ⟨f, hf⟩ := hm
    exact hf (t.hzL hc.1 hc.2 f)

theorem PF.equiv {E F E' F' : C} (k : ℤ) (e : ∀ m, (E ⟶ F⟦m⟧) ≃ₗ[ℂ] (E' ⟶ F'⟦m + k⟧)) (h : PF E F) : PF E' F' := by
  have e' : ∀ m, Nonempty ((E ⟶ F⟦m - k⟧) ≃ₗ[ℂ] (E' ⟶ F'⟦m⟧)) := fun m => by
    have := e (m - k)
    rw [sub_add_cancel] at this
    exact ⟨this⟩
  refine ⟨fun m => ?_, (h.2.image (· + k)).subset ?_⟩
  · have := h.1 (m - k)
    exact Module.Finite.equiv (e' m).some
  · rintro m ⟨f, hf⟩
    refine ⟨m - k, ⟨(e' m).some.symm f, fun h0 => hf ?_⟩, sub_add_cancel m k⟩
    exact (LinearEquiv.map_eq_zero_iff _).1 h0

theorem PF.shR {E F : C} (n : ℤ) (h : PF E F) : PF E (F⟦n⟧) :=
  h.equiv (-n) fun m => Linear.homCongr ℂ (Iso.refl _) ((shiftFunctorAdd' C n (m + -n) m (by ring)).app F)

theorem PF.shL' {E F : C} (n : ℤ) (h : PF E F) : PF (E⟦n⟧) F := h.equiv n fun m => shL E F rfl

theorem PF.zeroR {E F : C} (h : IsZero F) : PF E F := by
  have h1 : ∀ m : ℤ, ∀ f : E ⟶ F⟦m⟧, f = 0 := fun m f => ((isZero_shift m).2 h).eq_of_tgt _ _
  refine ⟨fun m => ?_, ?_⟩
  · have : Subsingleton (E ⟶ F⟦m⟧) := ⟨fun f g => (h1 m f).trans (h1 m g).symm⟩
    infer_instance
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro m ⟨f, hf⟩; exact hf (h1 m f)

theorem PF.zeroL {E F : C} (h : IsZero E) : PF E F := by
  have h1 : ∀ m : ℤ, ∀ f : E ⟶ F⟦m⟧, f = 0 := fun m f => h.eq_of_src _ _
  refine ⟨fun m => ?_, ?_⟩
  · have : Subsingleton (E ⟶ F⟦m⟧) := ⟨fun f g => (h1 m f).trans (h1 m g).symm⟩
    infer_instance
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro m ⟨f, hf⟩; exact hf (h1 m f)

/-- the pairing `Hom(S, E) → Hom(E, U)^*` of a functional `tr` on `Hom(S, U)` -/
noncomputable def Ph {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) (E : C) : (S ⟶ E) →ₗ[ℂ] Module.Dual ℂ (E ⟶ U) := (Linear.comp S E U).compr₂ tr

theorem Ph_apply {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) {E : C} (f : S ⟶ E) (g : E ⟶ U) : Ph tr E f g = tr (f ≫ g) := rfl

theorem Ph_nat {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) {E E' : C} (a : E ⟶ E') : (Linear.leftComp ℂ U a).dualMap.comp (Ph tr E) = (Ph tr E').comp (Linear.rightComp ℂ S a) := by
  ext f g
  show tr (f ≫ a ≫ g) = tr ((f ≫ a) ≫ g)
  rw [Category.assoc]

theorem dual_exact {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] (f : V₁ →ₗ[ℂ] V₂) (g : V₂ →ₗ[ℂ] V₃)
    (h : Function.Exact f g) : Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff] at h ⊢
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker, h]

theorem ex_co (S : C) {T : Triangle C} (hT : T ∈ distTriang C) : Function.Exact (Linear.rightComp ℂ S T.mor₁) (Linear.rightComp ℂ S T.mor₂) := fun x => by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT x hx
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    show (y ≫ T.mor₁) ≫ T.mor₂ = 0
    rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

theorem ex_yo (U : C) {T : Triangle C} (hT : T ∈ distTriang C) : Function.Exact (Linear.leftComp ℂ U T.mor₂) (Linear.leftComp ℂ U T.mor₁) := fun x => by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT x hx
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    show T.mor₁ ≫ T.mor₂ ≫ y = 0
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]

/-- the five lemma for the pairing -/
theorem ph_five {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) {T : Triangle C} (hT : T ∈ distTriang C) (h₀ : Function.Surjective (Ph tr (T.obj₃⟦(-1 : ℤ)⟧))) (h₁ : Function.Bijective (Ph tr T.obj₁))
    (h₃ : Function.Bijective (Ph tr T.obj₃)) (h₄ : Function.Injective (Ph tr (T.obj₁⟦(1 : ℤ)⟧))) : Function.Bijective (Ph tr T.obj₂) := by
  have t0 := inv_rot_of_distTriang _ hT
  have t2 := rot_of_distTriang _ hT
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (Linear.rightComp ℂ S T.invRotate.mor₁) (Linear.rightComp ℂ S T.mor₁) (Linear.rightComp ℂ S T.mor₂) (Linear.rightComp ℂ S T.mor₃)
    (Linear.leftComp ℂ U T.invRotate.mor₁).dualMap (Linear.leftComp ℂ U T.mor₁).dualMap (Linear.leftComp ℂ U T.mor₂).dualMap (Linear.leftComp ℂ U T.mor₃).dualMap
    (Ph tr (T.obj₃⟦(-1 : ℤ)⟧)) (Ph tr T.obj₁) (Ph tr T.obj₂) (Ph tr T.obj₃) (Ph tr (T.obj₁⟦(1 : ℤ)⟧))
    (Ph_nat tr _) (Ph_nat tr _) (Ph_nat tr _) (Ph_nat tr _)
    (ex_co S t0) (ex_co S hT) (ex_co S t2) (dual_exact _ _ (ex_yo U t0)) (dual_exact _ _ (ex_yo U hT)) (dual_exact _ _ (ex_yo U t2)) h₀ h₁ h₃ h₄

theorem ph_iso {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) {E E' : C} (e : E ≅ E') (h : Function.Bijective (Ph tr E)) : Function.Bijective (Ph tr E') := by
  have h1 : ⇑(Ph tr E') = (Linear.homCongr ℂ e.symm (Iso.refl U)).dualMap ∘ Ph tr E ∘ Linear.homCongr ℂ (Iso.refl S) e.symm := by
    funext f
    ext g
    show tr (f ≫ g) = tr (((𝟙 S ≫ f) ≫ e.inv) ≫ (e.hom ≫ g) ≫ 𝟙 U)
    congr 1
    simp
  rw [h1]
  exact (LinearEquiv.bijective _).comp (h.comp (LinearEquiv.bijective _))

theorem ph_zero {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) {E : C} (h : IsZero E) : Function.Bijective (Ph tr E) := by
  have h1 : Subsingleton (S ⟶ E) := ⟨fun f g => h.eq_of_tgt f g⟩
  have h2 : Subsingleton (E ⟶ U) := ⟨fun f g => h.eq_of_src f g⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, by
    ext g
    rw [Subsingleton.elim g 0, map_zero, map_zero]⟩⟩

/-- the pairing is perfect for all shifts of `E` -/
def PP {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) (E : C) : Prop := ∀ n : ℤ, Function.Bijective (Ph tr (E⟦n⟧))

theorem PP.tri {S U : C} {tr : (S ⟶ U) →ₗ[ℂ] ℂ} {A E D : C} (t : Tri A E D) (h1 : PP tr A) (h2 : PP tr D) : PP tr E := fun n => by
  obtain ⟨f, g, h, H⟩ := t.shift n
  exact ph_five tr H (ph_iso tr ((shiftFunctorAdd' C n (-1) (n + -1) rfl).app D) (h2 _)).2 (h1 n) (h2 n) (ph_iso tr ((shiftFunctorAdd' C n 1 (n + 1) rfl).app A) (h1 _)).1

theorem PP.zero {S U : C} {tr : (S ⟶ U) →ₗ[ℂ] ℂ} {E : C} (h : IsZero E) : PP tr E := fun n => ph_zero tr ((isZero_shift n).2 h)

theorem PP.sh {S U : C} {tr : (S ⟶ U) →ₗ[ℂ] ℂ} {E : C} (k : ℤ) (h : PP tr E) : PP tr (E⟦k⟧) := fun n => ph_iso tr ((shiftFunctorAdd' C k n (k + n) rfl).app E) (h _)

/-- a perfect pairing is not degenerate on the two sides -/
theorem PP.nd {S U : C} {tr : (S ⟶ U) →ₗ[ℂ] ℂ} {E : C} (h : PP tr E) :
    (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ U, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ U, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0 := by
  have h0 : Function.Bijective (Ph tr E) := ph_iso tr ((shiftFunctorZero C ℤ).app E) (h 0)
  constructor
  · intro f hf
    by_contra hc
    push Not at hc
    refine hf (h0.1 ?_)
    ext g
    rw [Ph_apply, hc g, map_zero, map_zero]; rfl
  · intro g hg
    by_contra hc
    push Not at hc
    refine hg ((Module.forall_dual_apply_eq_zero_iff ℂ g).1 fun φ => ?_)
    obtain ⟨f, rfl⟩ := h0.2 φ
    rw [Ph_apply, hc f, map_zero]

/-- the base case: a pairing that is not degenerate on the left, between spaces of the same dimension -/
theorem ph_base {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) (htr : ∀ f, tr f = 0 → f = 0) {E : C} [Module.Finite ℂ (S ⟶ E)] [Module.Finite ℂ (E ⟶ U)] (hd : Module.finrank ℂ (S ⟶ E) = Module.finrank ℂ (E ⟶ U))
    (h : ∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ U, f ≫ g ≠ 0) : Function.Bijective (Ph tr E) := by
  have h1 : Function.Injective (Ph tr E) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hc
    obtain ⟨g, hg⟩ := h f hc
    exact hg (htr _ (LinearMap.congr_fun hf g))
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans Subspace.dual_finrank_eq.symm)).1 h1⟩

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES SMCD

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

/-- the triangle of a cone in `D` -/
theorem tri_cone {M N : Mdl h} (g : Cl M N) (m1 : FinCoh h (Hof M)) (m2 : KProj h (Hof M)) (n1 : FinCoh h (Hof N)) (n2 : KProj h (Hof N)) :
    Tri (ofM M m1 m2) (ofM N n1 n2) (ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2)) := by
  obtain ⟨G, hG⟩ := (FinCoh h ⊓ KProj h).ι.map_surjective (X := ofM M m1 m2) (Y := ofM N n1 n2) (Hm g)
  obtain ⟨Z, G2, G3, hT⟩ := distinguished_cocone_triangle G
  have h2 := (FinCoh h ⊓ KProj h).ι.map_distinguished (Triangle.mk G G2 G3) hT
  have e : Z.obj ≅ Hof (cone g) := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h2 (coneTriangle_distinguished g) (Iso.refl _) (Iso.refl _) (by
    show (FinCoh h ⊓ KProj h).ι.map G ≫ 𝟙 _ = 𝟙 _ ≫ Hm g
    rw [hG]; exact (Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨e'⟩ := dq_iso (X := Z) (Y := ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2)) e
  exact Tri.iso ⟨_, _, _, hT⟩ (Iso.refl _) (Iso.refl _) e'.symm

/-- a class of objects of a triangulated category that contains the zero objects and is closed under extensions and shifts -/
structure Thick {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : C → Prop) : Prop where
  zero : ∀ E, IsZero E → P E
  tri : ∀ A E D, Tri A E D → P A → P D → P E
  sh : ∀ E (n : ℤ), P E → P (E⟦n⟧)

theorem Thick.iso {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : C → Prop} (hP : Thick P) {E F : C} (e : E ≅ F) (hE : P E) : P F :=
  hP.tri _ _ _ (tri_zero_right e (isZero_zero C)) hE (hP.zero _ (isZero_zero C))

theorem prop_cone {P : D h → Prop} (hP : Thick P) {M N : Mdl h} (g : Cl M N) (m1 : FinCoh h (Hof M)) (m2 : KProj h (Hof M)) (n1 : FinCoh h (Hof N)) (n2 : KProj h (Hof N))
    (h1 : P (ofM N n1 n2)) (h2 : P (ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2))) : P (ofM M m1 m2) :=
  hP.tri _ _ _ (tri_cone g m1 m2 n1 n2).inv (hP.sh _ _ h2) h1

theorem prop_shift {P : D h → Prop} (hP : Thick P) {M : Mdl h} (m1 : FinCoh h (Hof M)) (m2 : KProj h (Hof M)) (n : ℤ) (h1 : P (ofM (M.shift n) (fin_shift m1 n) (kproj_shift m2 n))) : P (ofM M m1 m2) := by
  obtain ⟨e⟩ := dq_iso (X := (ofM M m1 m2)⟦n⟧) (Y := ofM (M.shift n) (fin_shift m1 n) (kproj_shift m2 n)) (((FinCoh h ⊓ KProj h).ι.commShiftIso n).app (ofM M m1 m2))
  have h2 := hP.sh _ (-n) (hP.iso e.symm h1)
  exact hP.iso ((shiftFunctorCompIsoId (D h) n (-n) (add_neg_cancel n)).app _) h2

end Gen

section Quiver

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem ind_step (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {P : DQ Q → Prop} (hP : Thick P) (h0 : ∀ i, P (So Q i)) (m : ℕ)
    (ih : ∀ m' < m, ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m' → P (ofM M m1 m2))
    {E : Mdl (gam Q)} (e1 : FinCoh (gam Q) (Hof E)) (e2 : KProj (gam Q) (Hof E)) (hE0 : Module.finrank ℂ (Coh E) = m) {z : E} (hEz : z ∈ E.grading 0) (hEd : E.differential z = 0)
    (hEn : ∀ y, E.differential y ≠ z) (hEt : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) : P (ofM E e1 e2) := by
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
  exact prop_cone hP g e1 e2 (fin_of_isSm (isSm_Sm i)) (kproj_S i) (h0 i) (ih _ (hE0 ▸ hlt) (cone g) (cone_fin g e1 (fin_of_isSm (isSm_Sm i))) (kproj_cone g e2 (kproj_S i)) rfl)

theorem ind_aux (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {P : DQ Q → Prop} (hP : Thick P) (h0 : ∀ i, P (So Q i)) (m : ℕ) :
    ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m → P (ofM M m1 m2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M m1 m2 hm
    have : Module.Finite ℂ (Coh M) := m1
    by_cases h1 : Module.finrank ℂ (Coh M) = 0
    · exact hP.zero _ (dq_zero (X := ofM M m1 m2) (isZero_of m2 (acyclic_of_finrank h1)))
    obtain ⟨n, ⟨z, hz, hdz, hzn⟩, htop⟩ := exists_top M m1 h1
    refine prop_shift hP m1 m2 n (ind_step hQ hP h0 m ih (E := M.shift n) (z := z) (fin_shift m1 n) (kproj_shift m2 n) ((finrank_shift M n).trans hm) ?_ ?_ ?_ ?_)
    · rw [shift_grading, zero_add]; exact hz
    · exact (shift_differential_apply M n z).trans (by rw [hdz, smul_zero])
    · exact fun y hy => hzn (((n.negOnePow : ℤˣ) : ℤ) • y) ((sgn M n y).symm.trans hy)
    · intro p hp z hz hdz
      rw [shift_grading] at hz
      obtain ⟨y, hy⟩ := htop (p + n) (by omega) z hz (cyc_shift M n z hdz)
      obtain ⟨y', hy'⟩ := bnd_shift M n y
      exact ⟨y', hy'.trans hy⟩

/-- **generation**: a class of objects of `D` that contains the simple objects and is closed under extensions and shifts is all of `D` -/
theorem ind_all (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {P : DQ Q → Prop} (hP : Thick P) (h0 : ∀ i, P (So Q i)) (E : DQ Q) : P E :=
  ind_aux hQ hP h0 _ E.obj.obj E.property.1 E.property.2 rfl

end Quiver

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES SMCD

section Cat

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem thick_R (E : C) : Thick (PF E) := ⟨fun _ h => PF.zeroR h, fun _ _ _ t => PF.triR t, fun _ n => PF.shR n⟩

theorem thick_L : Thick fun E : C => ∀ F, PF E F := ⟨fun _ h _ => PF.zeroL h, fun _ _ _ t h1 h2 F => PF.triL t (h1 F) (h2 F), fun _ n h F => PF.shL' n (h F)⟩

theorem thick_P {S U : C} (tr : (S ⟶ U) →ₗ[ℂ] ℂ) : Thick (PP tr) := ⟨fun _ h => PP.zero h, fun _ _ _ t => PP.tri t, fun _ n => PP.sh n⟩

theorem PF.fin {E F : C} (h : PF E F) : Module.Finite ℂ (E ⟶ F) := by
  have := h.1 0
  exact Module.Finite.equiv (Linear.homCongr ℂ (Iso.refl E) ((shiftFunctorZero C ℤ).app F))

theorem fr_iso {E E' F F' : C} (e : E ≅ E') (f : F ≅ F') (m : ℤ) : Module.finrank ℂ (E ⟶ F⟦m⟧) = Module.finrank ℂ (E' ⟶ F'⟦m⟧) :=
  (Linear.homCongr ℂ e ((shiftFunctor C m).mapIso f)).finrank_eq

/-- the pairing `Hom(S, E) × Hom(E, S[3]) → Hom(S, S[3])` is not degenerate, for each `E` -/
def Nd (S : C) : Prop := ∀ E : C, (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦(3 : ℤ)⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦(3 : ℤ)⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

theorem Nd.iso {S S' : C} (e : S ≅ S') (h : Nd S) : Nd S' := fun E => by
  have h3 : ∀ {X : C} (x : X ⟶ S⟦(3 : ℤ)⟧), x ≫ e.hom⟦(3 : ℤ)⟧' = 0 → x = 0 := fun x hx => by
    have := congrArg (· ≫ e.inv⟦(3 : ℤ)⟧') hx
    simpa [← Functor.map_comp] using this
  constructor
  · intro f hf
    obtain ⟨g, hg⟩ := (h E).1 (e.hom ≫ f) (fun h0 => hf (by simpa using congrArg (e.inv ≫ ·) h0))
    refine ⟨g ≫ e.hom⟦3⟧', fun h0 => hg (h3 _ ?_)⟩
    rw [Category.assoc, Category.assoc, h0, comp_zero]
  · intro g hg
    obtain ⟨f, hf⟩ := (h E).2 (g ≫ e.inv⟦3⟧') (fun h0 => hg (by simpa [← Functor.map_comp] using congrArg (· ≫ e.hom⟦(3 : ℤ)⟧') h0))
    refine ⟨e.inv ≫ f, fun h0 => hf ?_⟩
    have h1 : f ≫ g = 0 := by simpa using congrArg (e.hom ≫ ·) h0
    rw [← Category.assoc, h1, zero_comp]

end Cat

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

theorem dqHom_apply {X Y : D h} (n : ℤ) (f : X ⟶ Y⟦n⟧) : dqHom X Y n f = (FinCoh h ⊓ KProj h).ι.map f ≫ ((FinCoh h ⊓ KProj h).ι.commShiftIso n).hom.app Y := by
  show (𝟙 _ ≫ (FinCoh h ⊓ KProj h).ι.map f) ≫ _ = _
  rw [Category.id_comp]; rfl

/-- a composition in the homotopy category that is not 0 gives one in `D` -/
theorem nd_lift {X Y Z : D h} {n k : ℤ} (f : X ⟶ Y⟦n⟧) (g : Y.obj⟦n⟧ ⟶ Z.obj⟦k⟧) (hg : dqHom X Y n f ≫ g ≠ 0) : ∃ g' : Y⟦n⟧ ⟶ Z⟦k⟧, f ≫ g' ≠ 0 := by
  let P := FinCoh h ⊓ KProj h
  obtain ⟨g', hg'⟩ := P.ι.map_surjective (X := Y⟦n⟧) (Y := Z⟦k⟧) ((P.ι.commShiftIso n).hom.app Y ≫ g ≫ (P.ι.commShiftIso k).inv.app Z)
  refine ⟨g', fun h0 => hg ?_⟩
  have h1 : P.ι.map f ≫ P.ι.map g' = 0 := by rw [← Functor.map_comp, h0, Functor.map_zero]
  rw [hg'] at h1
  have h2 := congrArg (· ≫ (P.ι.commShiftIso k).hom.app Z) h1
  simp only [Category.assoc, Iso.inv_hom_id_app, zero_comp] at h2
  rw [dqHom_apply, Category.assoc, ← h2]
  congr 2
  exact (Category.comp_id _).symm

end Gen

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem nh_zero [DecidableEq Q] (i j : Q) {m : ℤ} (h0 : m ≠ 0) (h1 : m ≠ 1) (h2 : m ≠ 2) (h3 : m ≠ 3) : nh i j m = 0 := by
  unfold nh; simp [h0, h1, h2, h3]

theorem nh_symm [DecidableEq Q] (i j : Q) (m : ℤ) : nh i j m = nh j i (3 - m) := by
  unfold nh
  have e1 : (3 - m = 1) ↔ m = 2 := by omega
  have e2 : (3 - m = 2) ↔ m = 1 := by omega
  have e3 : (3 - m = 0 ∨ 3 - m = 3) ↔ (m = 0 ∨ m = 3) := by omega
  have e4 : j = i ↔ i = j := eq_comm
  simp only [e1, e2, e3, e4]
  omega

theorem pf_So (i j : Q) : PF (So Q i) (So Q j) := by
  classical
  refine ⟨fin_So i j, Set.Finite.subset (Set.toFinite {0, 1, 2, 3}) ?_⟩
  rintro m ⟨f, hf⟩
  by_contra hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  have h1 := (dim_So i j m).trans (nh_zero i j hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  have := fin_So i j m
  have := Module.finrank_zero_iff.1 h1
  exact hf (Subsingleton.elim _ _)

/-- **K3 (b)**: all Hom spaces of `D` are finite-dimensional, and `Hom(E, F[m]) = 0` for all but finitely many `m` -/
theorem pf_all (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (E F : DQ Q) : PF E F :=
  ind_all hQ (P := fun E => ∀ F, PF E F) thick_L (fun i => ind_all hQ (thick_R (So Q i)) (pf_So i)) E F

theorem nd_So (i j : Q) (n : ℤ) (f : So Q i ⟶ (So Q j)⟦n⟧) (hf : f ≠ 0) : ∃ g : (So Q j)⟦n⟧ ⟶ (So Q i)⟦(3 : ℤ)⟧, f ≫ g ≠ 0 := by
  have h0 : dqHom (So Q i) (So Q j) n f ≠ 0 := fun h => hf ((LinearEquiv.map_eq_zero_iff _).1 h)
  obtain ⟨f1, hf1⟩ := rep (M := Sm i) (N := (Sm j).shift n) (dqHom (So Q i) (So Q j) n f)
  obtain ⟨g1, hg1⟩ := nondeg_cl f1 (fun h => h0 (hf1.symm.trans h))
  obtain ⟨g2, hg2⟩ := (comp_bij (P := (Sm j).shift n) (kproj_shift (kproj_S j) n) (aug i) (aug_acyclic i) 3).2 (Hm g1)
  refine nd_lift f g2 fun h1 => hg1 ?_
  have h2 : Hm (f1 ≫ g1) = Hm (0 : Cl (Sm i) (Cj i 3)) := by
    refine ((dgClosedToHomotopy ℂ).map_comp _ _).trans ?_
    refine (congrArg (Hm f1 ≫ ·) hg2.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (Hm (aug i))⟦(3 : ℤ)⟧') ((congrArg (· ≫ g2) hf1).trans h1)).trans ?_
    exact zero_comp.trans ((dgClosedToHomotopy ℂ).map_zero _ _).symm
  have h3 := Hm_inj i i 3 h2
  have h4 := congrArg (fun f => closedHom f (ve i (gt i))) h3
  simp only [closedHom_comp, closedHom_zero] at h4
  exact h4

theorem perf_So (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) : Nd (So Q i) := by
  classical
  have h1 : Module.finrank ℂ (So Q i ⟶ (So Q i)⟦(3 : ℤ)⟧) = Module.finrank ℂ ℂ := by
    rw [dim_So, Module.finrank_self]; simp [nh]
  have := fin_So i i 3
  let tr : (So Q i ⟶ (So Q i)⟦(3 : ℤ)⟧) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ h1
  intro E
  refine PP.nd (tr := tr.toLinearMap) (ind_all hQ (thick_P _) (fun j n => ?_) E)
  have := fin_So i j n
  have e : (So Q j ⟶ (So Q i)⟦3 - n⟧) ≃ₗ[ℂ] ((So Q j)⟦n⟧ ⟶ (So Q i)⟦(3 : ℤ)⟧) := shL _ _ (by ring)
  have := fin_So j i (3 - n)
  have : Module.Finite ℂ ((So Q j)⟦n⟧ ⟶ (So Q i)⟦(3 : ℤ)⟧) := Module.Finite.equiv e
  refine ph_base _ (fun f hf => (LinearEquiv.map_eq_zero_iff tr).1 hf) ?_ (nd_So i j n)
  rw [← e.finrank_eq, dim_So, dim_So, nh_symm]

end Quiver

end HEART

end

section

namespace HEART

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG SIMPLES SMCD

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem iso_So (hQ : NoCirc B) {i : B} {S : DQ B} (hS : IsSimpleAt i S) : Nonempty (S ≅ So B i) :=
  simple_unique (i := i) ⟨fun b => absurd (hQ i b.toPath) (by simp)⟩ hS (isSimpleAt_So i)

section Cat

universe v u w

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] {I : Type w}

theorem thick_up (S : I → C) : Thick fun E => ∃ m, Up S m E :=
  ⟨fun _ h => ⟨0, .zero h⟩, fun _ _ _ t ⟨a, ha⟩ ⟨b, hb⟩ => ⟨min a b, ExtCl.tri t (Up.mono (min_le_left a b) ha) (Up.mono (min_le_right a b) hb)⟩, fun _ n ⟨a, ha⟩ => ⟨a + n, (up_shift n rfl).2 ha⟩⟩

theorem k0_same {S : I → C} (h : ∃ b : Module.Basis I ℤ (K0FREE.K0 C), ∀ i, b i = K0FREE.cls (S i)) : ∃ b : Module.Basis I ℤ (K0 C), ∀ i, b i = cls (S i) := h

theorem up_self (S : I → C) (i : I) : ∃ m, Up S m (S i) := ⟨0, up_gen S i⟩

end Cat

theorem gen_up (hQ : NoCirc B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) (E : DQ B) : ∃ m, Up S m E :=
  ind_all hQ (thick_up S) (fun i => (thick_up S).iso (iso_So hQ (hS i)).some (up_self S i)) E

theorem k2 (hQ : NoCirc B) : K2 B :=
  ⟨⟨So B, isSimpleAt_So⟩, fun S hS => ⟨fun S' hS' i => ⟨(iso_So hQ (hS i)).some ≪≫ (iso_So hQ (hS' i)).some.symm⟩, k0_same (K0FREE.basis_D hQ S hS).1, gen_up hQ hS⟩⟩

theorem k3b (hQ : NoCirc B) : K3b B := by
  refine ⟨fun E F => (pf_all hQ E F).fin, fun E F => (pf_all hQ E F).2, fun S hS i j m => ?_⟩
  rw [fr_iso (iso_So hQ (hS i)).some (iso_So hQ (hS j)).some m, dim_So]
  unfold nh
  by_cases h0 : m = 0
  · subst h0; simp
  by_cases h1 : m = 1
  · subst h1; simp
  by_cases h2 : m = 2
  · subst h2; simp
  by_cases h3 : m = 3
  · subst h3; simp
  simp [h0, h1, h2, h3]

theorem k4 (hQ : NoCirc B) : K4 B := fun i S hS => (perf_So hQ i).iso (iso_So hQ hS).some.symm

end HEART

end
