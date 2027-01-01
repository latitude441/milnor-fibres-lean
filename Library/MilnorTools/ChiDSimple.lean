/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AcyclicOfFinrank

@[expose] public section

/-!
# The classes of the simple objects are a basis of K₀

HAND PROOF. The file proves `unitProof_K0FREE`.
(1) For a complex with a sign operator the cohomology is the sum of an even and an odd part (`Hq`, `sg`).
(2) The cone sequence is exact. This is checked by hand on cocycles, and it gives a count of dimensions for each parity (`cone_count`).
(3) So the Euler characteristic χ_i at the node i is additive on cones (`chi_cone`). It is the same for isomorphic objects of the homotopy category (`chi_iso`). So χ_i is additive on the triangles of the category (`isAddG_D`).
(4) χ_i(S_j) = δ_ij (`chi_simple`).
(5) If the quiver has no closed path, an additive function that is 0 on all S_i is 0 (`k0gen`). With (3) and (4), each choice of values on the S_i comes from exactly one additive function (`ex_f`, `ex_un`). This gives inverse maps between K₀ and the free group on the nodes (`basis`).
(6) The quiver of an oriented diagram of a finite Coxeter group has no closed path, so (5) applies.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace K0FREE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.DG SIMPLES

section Cat

universe v u

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- the subgroup of the relations `[E_2] - [E_1] - [E_3]`, one for each distinguished triangle `E_1 → E_2 → E_3 → E_1[1]` -/
def Rel : AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure {r | ∃ t ∈ distTriang C, r = FreeAbelianGroup.of t.obj₂ - FreeAbelianGroup.of t.obj₁ - FreeAbelianGroup.of t.obj₃}

/-- **The Grothendieck group** `K_0(C)` of a triangulated category: the free abelian group on the objects modulo the relations of the distinguished triangles. -/
abbrev K0 : Type u := FreeAbelianGroup C ⧸ Rel C

variable {C}

/-- the class `[X]` of an object in `K_0(C)` -/
def cls (X : C) : K0 C := QuotientAddGroup.mk (FreeAbelianGroup.of X)

/-- The classes of the family `S` are a basis of `K_0(C)`, in three forms.
(a) `K_0(C)` is a free abelian group with the basis `[S_i]`.
(b) For each abelian group `G` and each family `g_i` in `G` there is exactly one additive function `f` of the objects with `f(S_i) = g_i`.
(c) `Hom(K_0(C), ℂ) = ℂ^B` by `Z ↦ (Z(S_i))_i`, for the additive functions `Z` and for the homomorphisms `K_0(C) → ℂ`. -/
def IsK0Basis {B : Type} (S : B → C) : Prop :=
  (∃ b : Module.Basis B ℤ (K0 C), ∀ i, b i = cls (S i)) ∧
  (∀ (G : Type u) [AddCommGroup G] (g : B → G), ∃! f : C → G, IsAddG f ∧ ∀ i, f (S i) = g i) ∧
  Function.Bijective (fun (Z : {Z : C → ℂ // IsAdd Z}) (i : B) => Z.1 (S i)) ∧
  Function.Bijective (fun (Z : K0 C →+ ℂ) (i : B) => Z (cls (S i)))

end Cat

def UNIT_K0FREE : Prop :=
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], ∃ χ : B → DQ B → ℤ, (∀ i, IsAddG (χ i)) ∧ (∀ i S, IsSimpleAt i S → χ i S = 1) ∧ ∀ i j S, i ≠ j → IsSimpleAt j S → χ i S = 0) ∧
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ (i : B) (p : Quiver.Path i i), p.length = 0) → ∀ S : B → DQ B, IsSimples S → IsK0Basis S) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S → IsK0Basis S)

end K0FREE

end

section

namespace K0FREE

section Lin

variable {V N : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]

/-- the cocycles in the image of the projection `p` -/
def Zs (d p : V →ₗ[ℂ] V) : Submodule ℂ V where
  carrier := {x | d x = 0 ∧ p x = x}
  add_mem' := fun {x y} hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2]⟩
  zero_mem' := ⟨map_zero _, map_zero _⟩
  smul_mem' := fun c x hx => ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2]⟩

/-- the part of the cohomology `ker d / im d` in the image of the projection `p` -/
abbrev Hq (d p : V →ₗ[ℂ] V) : Type := Zs d p ⧸ (LinearMap.range d).comap (Zs d p).subtype

/-- the class of a cocycle -/
def hc {d p : V →ₗ[ℂ] V} (x : V) (hx : x ∈ Zs d p) : Hq d p := ((LinearMap.range d).comap (Zs d p).subtype).mkQ ⟨x, hx⟩

theorem hc_zero {d p : V →ₗ[ℂ] V} {x : V} (hx : x ∈ Zs d p) : hc x hx = 0 ↔ ∃ y, d y = x := by
  unfold hc; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl

theorem hc_eq {d p : V →ₗ[ℂ] V} {x x' : V} (hx : x ∈ Zs d p) (hx' : x' ∈ Zs d p) : hc x hx = hc x' hx' ↔ ∃ y, d y = x - x' := by
  rw [← sub_eq_zero, ← hc_zero (Submodule.sub_mem _ hx hx')]; rfl

theorem hc_ind {d p : V →ₗ[ℂ] V} (a : Hq d p) : ∃ x, ∃ hx : x ∈ Zs d p, hc x hx = a := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a; exact ⟨x.1, x.2, rfl⟩

/-- the map of the cohomology of a linear map that respects cocycles and boundaries -/
def hmap {d p : V →ₗ[ℂ] V} {d' p' : N →ₗ[ℂ] N} (F : V →ₗ[ℂ] N) (hz : ∀ x ∈ Zs d p, F x ∈ Zs d' p') (hb : ∀ x, ∃ y, d' y = F (d x)) : Hq d p →ₗ[ℂ] Hq d' p' :=
  Submodule.mapQ _ _ (F.restrict hz) (by rintro ⟨_, _⟩ ⟨u, rfl⟩; exact hb u)

/-- `f`, `d`, `d'` and the projections `p`, `q` of the two parities: the relations -/
structure Rl (d p q : V →ₗ[ℂ] V) : Prop where
  dd : ∀ x, d (d x) = 0
  pp : ∀ x, p (p x) = p x
  pd : ∀ x, p (d x) = d (q x)
  qd : ∀ x, q (d x) = d (p x)

theorem fz {d p : V →ₗ[ℂ] V} {d' p' : N →ₗ[ℂ] N} {f : V →ₗ[ℂ] N} (hf : ∀ x, f (d x) = d' (f x)) (hp : ∀ x, f (p x) = p' (f x)) : ∀ x ∈ Zs d p, f x ∈ Zs d' p' :=
  fun x hx => ⟨by rw [← hf, hx.1, map_zero], by rw [← hp, hx.2]⟩

/-- the map of the cohomology of a chain map -/
def cmap {d p : V →ₗ[ℂ] V} {d' p' : N →ₗ[ℂ] N} (f : V →ₗ[ℂ] N) (hf : ∀ x, f (d x) = d' (f x)) (hp : ∀ x, f (p x) = p' (f x)) : Hq d p →ₗ[ℂ] Hq d' p' :=
  hmap f (fz hf hp) fun x => ⟨f x, (hf x).symm⟩

/-- the dimension of the cohomology of a cone, one parity -/
theorem cone_count {d p q : V →ₗ[ℂ] V} {d' p' q' : N →ₗ[ℂ] N} (h : Rl d p q) (h' : Rl d' p' q') (f : V →ₗ[ℂ] N) (hf : ∀ x, f (d x) = d' (f x)) (hp : ∀ x, f (p x) = p' (f x)) (hq : ∀ x, f (q x) = q' (f x))
    {D P : V × N →ₗ[ℂ] V × N} (hD : ∀ x y, D (x, y) = (-d x, f x + d' y)) (hP : ∀ x y, P (x, y) = (q x, p' y))
    [Module.Finite ℂ (Hq d q)] [Module.Finite ℂ (Hq d' p')] [Module.Finite ℂ (Hq D P)] :
    Module.finrank ℂ (Hq D P) + Module.finrank ℂ (LinearMap.range (cmap f hf hp)) + Module.finrank ℂ (LinearMap.range (cmap f hf hq)) = Module.finrank ℂ (Hq d' p') + Module.finrank ℂ (Hq d q) := by
  have hZ (x : V) (y : N) : (x, y) ∈ Zs D P ↔ (d x = 0 ∧ q x = x) ∧ f x + d' y = 0 ∧ p' y = y := by
    show D (x, y) = 0 ∧ P (x, y) = (x, y) ↔ _
    rw [hD, hP, Prod.mk_eq_zero, Prod.mk.injEq, neg_eq_zero]; tauto
  let ψ : Hq D P →ₗ[ℂ] Hq d q := hmap (LinearMap.fst ℂ V N) (fun ⟨x, y⟩ hx => ((hZ x y).1 hx).1) fun ⟨x, y⟩ => ⟨-x, by rw [hD, map_neg]; rfl⟩
  let j : Hq d' p' →ₗ[ℂ] Hq D P := hmap (LinearMap.inr ℂ V N) (fun y hy => (hZ 0 y).2 ⟨⟨map_zero _, map_zero _⟩, by rw [map_zero, zero_add, hy.1], hy.2⟩)
    fun y => ⟨(0, y), by rw [hD, map_zero, map_zero, neg_zero, zero_add]; rfl⟩
  have e1 : LinearMap.range ψ = LinearMap.ker (cmap f hf hq) := by
    ext a
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨⟨x, y⟩, hx, rfl⟩ := hc_ind c
      refine (hc_zero _).2 ⟨-y, ?_⟩
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_left ((hZ x y).1 hx).2.1).symm
    · intro ha
      obtain ⟨x, hx, rfl⟩ := hc_ind a
      obtain ⟨v, hv⟩ := (hc_zero _).1 (show hc (f x) _ = 0 from ha)
      refine ⟨hc (x, -p' v) ((hZ _ _).2 ⟨hx, ?_, by rw [map_neg, h'.pp]⟩), rfl⟩
      rw [map_neg, ← h'.qd, hv, ← hq, hx.2, add_neg_cancel]
  have e2 : LinearMap.ker ψ = LinearMap.range j := by
    ext c
    constructor
    · intro ha
      obtain ⟨⟨x, y⟩, hx, rfl⟩ := hc_ind c
      obtain ⟨u, hu⟩ := (hc_zero _).1 (show hc x _ = 0 from ha)
      have hx' := (hZ x y).1 hx
      have hu' : d (p u) = x := by rw [← h.qd, hu, hx'.1.2]
      refine ⟨hc (y + f (p u)) ⟨?_, ?_⟩, (hc_eq _ _).2 ⟨(p u, 0), ?_⟩⟩
      · rw [map_add, ← hf, hu', add_comm]; exact hx'.2.1
      · rw [map_add, hx'.2.2, ← hp, h.pp]
      · show D (p u, 0) = ((0 : V), y + f (p u)) - (x, y)
        rw [hD, hu', map_zero, add_zero, Prod.mk_sub_mk, zero_sub, add_sub_cancel_left]
    · rintro ⟨b, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hc_ind b
      exact (hc_zero _).2 ⟨0, map_zero _⟩
  have e3 : LinearMap.ker j = LinearMap.range (cmap f hf hp) := by
    ext b
    constructor
    · intro hb
      obtain ⟨y, hy, rfl⟩ := hc_ind b
      obtain ⟨⟨u, v⟩, hu⟩ := (hc_zero _).1 (show hc ((0 : V), y) _ = 0 from hb)
      rw [hD, Prod.mk.injEq, neg_eq_zero] at hu
      refine ⟨hc (p u) ⟨by rw [← h.qd, hu.1, map_zero], h.pp u⟩, (hc_eq _ _).2 ⟨-q' v, ?_⟩⟩
      show d' (-q' v) = f (p u) - y
      rw [map_neg, ← h'.pd, hp]
      have h1 : p' (f u) + p' (d' v) = y := by rw [← map_add, hu.2, hy.2]
      rw [← h1]; abel
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hc_ind a
      exact (hc_zero _).2 ⟨(x, 0), by rw [hD, hx.1, map_zero, add_zero, neg_zero]; rfl⟩
  have n1 := LinearMap.finrank_range_add_finrank_ker ψ
  have n2 := LinearMap.finrank_range_add_finrank_ker j
  have n3 := LinearMap.finrank_range_add_finrank_ker (cmap f hf hq)
  rw [e1, e2] at n1
  rw [e3] at n2
  omega

/-- each part of a finite-dimensional cohomology is finite-dimensional -/
theorem fin_Hq {d : V →ₗ[ℂ] V} (p : V →ₗ[ℂ] V) [Module.Finite ℂ (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype)] : Module.Finite ℂ (Hq d p) := by
  let F : Hq d p →ₗ[ℂ] LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype :=
    Submodule.mapQ _ _ (Submodule.inclusion fun x hx => hx.1) fun x hx => hx
  refine Module.Finite.of_injective F ((injective_iff_map_eq_zero F).2 fun a ha => ?_)
  obtain ⟨x, hx, rfl⟩ := hc_ind a
  have h1 : ((LinearMap.range d).comap (LinearMap.ker d).subtype).mkQ ⟨x, hx.1⟩ = 0 := ha
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact (hc_zero hx).2 h1

end Lin

end K0FREE

end

section

namespace K0FREE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Ops

variable (M : Mdl (gam Q))

/-- the sign operator: `x ↦ (-1)^n x` on the piece of degree `n` -/
noncomputable def sg : M →ₗ[ℂ] M :=
  (DirectSum.toModule ℂ ℤ M fun n => ((n.negOnePow : ℤˣ) : ℤ) • (M.grading n).subtype).comp (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

theorem sg_of {n : ℤ} {x : M} (hx : x ∈ M.grading n) : sg M x = ((n.negOnePow : ℤˣ) : ℤ) • x := by
  unfold sg
  rw [LinearMap.comp_apply]
  have h1 : (DirectSum.decomposeLinearEquiv M.grading).toLinearMap x = DirectSum.lof ℂ ℤ (fun n => M.grading n) n ⟨x, hx⟩ := DirectSum.decompose_of_mem _ hx
  rw [h1, DirectSum.toModule_lof]; rfl

/-- two linear maps that agree on the homogeneous elements are equal -/
theorem ext_gr {N : Type} [AddCommGroup N] [Module ℂ N] {F G : M →ₗ[ℂ] N} (h : ∀ n, ∀ x ∈ M.grading n, F x = G x) (x : M) : F x = G x := by
  classical
  rw [← DirectSum.sum_support_decompose M.grading x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => h n _ (SetLike.coe_mem _)

theorem sg_sg (x : M) : sg M (sg M x) = x := by
  refine ext_gr M (F := (sg M).comp (sg M)) (G := LinearMap.id) (fun n x hx => ?_) x
  rw [LinearMap.comp_apply, sg_of M hx, map_zsmul, sg_of M hx, smul_smul, sgn_sq, one_smul]; rfl

theorem sg_d (x : M) : sg M (M.differential x) = -M.differential (sg M x) := by
  refine ext_gr M (F := (sg M).comp M.differential) (G := -(M.differential.comp (sg M))) (fun n x hx => ?_) x
  have h1 : M.differential x ∈ M.grading (n + 1) := M.isCurvedDGRightModule.isHomogeneous.map_mem hx
  rw [LinearMap.comp_apply, sg_of M h1, LinearMap.neg_apply, LinearMap.comp_apply, sg_of M hx, map_zsmul, Int.negOnePow_succ, Units.val_neg, neg_smul]

variable (i : Q)

/-- the action of the idempotent `e_i` -/
noncomputable def ea : M →ₗ[ℂ] M where
  toFun x := op (ei i) • x
  map_add' := smul_add _
  map_smul' c x := smul_comm _ _ _

theorem ea_apply (x : M) : ea M i x = op (ei i) • x := rfl

theorem ea_ea (x : M) : ea M i (ea M i x) = ea M i x := by
  rw [ea_apply, ea_apply, ← mul_smul, ← op_mul, ei_mul]

theorem ea_mem {n : ℤ} {x : M} (hx : x ∈ M.grading n) : ea M i x ∈ M.grading n := act_mem M (zero_add n) (ei_mem i) hx

theorem ea_sg (x : M) : ea M i (sg M x) = sg M (ea M i x) := by
  refine ext_gr M (F := (ea M i).comp (sg M)) (G := (sg M).comp (ea M i)) (fun n x hx => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sg_of M hx, map_zsmul, sg_of M (ea_mem M i hx)]

theorem ea_d (x : M) : ea M i (M.differential x) = M.differential (ea M i x) := (d_op M i x).symm

/-- the projection to the part of the parity `ε = ±1` at the node `i`: `x ↦ (x e_i + ε σ(x e_i)) / 2` -/
noncomputable def pr (ε : ℂ) : M →ₗ[ℂ] M := (1 / 2 : ℂ) • (ea M i + ε • (sg M).comp (ea M i))

theorem pr_apply (ε : ℂ) (x : M) : pr M i ε x = (1 / 2 : ℂ) • (ea M i x + ε • sg M (ea M i x)) := rfl

theorem rl {ε : ℂ} (hε : ε * ε = 1) : Rl M.differential (pr M i ε) (pr M i (-ε)) := by
  have pd (ε : ℂ) (x : M) : pr M i ε (M.differential x) = M.differential (pr M i (-ε) x) := by
    rw [pr_apply, pr_apply, ea_d, sg_d, map_smul, map_add, map_smul, smul_neg, neg_smul]
  refine ⟨sq0 M, fun x => ?_, pd ε, fun x => ?_⟩
  · have h1 : ea M i (pr M i ε x) = pr M i ε x := by
      rw [pr_apply, map_smul, map_add, map_smul, ea_sg, ea_ea]
    have h2 : ε • sg M (pr M i ε x) = pr M i ε x := by
      rw [pr_apply, map_smul, map_add, map_smul, sg_sg, smul_comm ε, smul_add, smul_smul ε ε, hε, one_smul, add_comm]
    rw [pr_apply M i ε (pr M i ε x), h1, h2, ← two_smul ℂ, smul_smul]; norm_num
  · rw [pd (-ε), neg_neg]

end Ops

section Closed

variable {M N : Mdl (gam Q)} (g : Cl M N) (i : Q) (ε : ℂ)

/-- a closed map, as a linear map over `ℂ` -/
noncomputable abbrev gl : M →ₗ[ℂ] N := (closedHom g).restrictScalars ℂ

theorem gl_sg (x : M) : gl g (sg M x) = sg N (gl g x) := by
  refine ext_gr M (F := (gl g).comp (sg M)) (G := (sg N).comp (gl g)) (fun n x hx => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sg_of M hx, map_zsmul, sg_of N (show gl g x ∈ N.grading n from closedHom_mem g hx)]

theorem gl_ea (x : M) : gl g (ea M i x) = ea N i (gl g x) := (closedHom g).map_smul _ _

theorem gl_pr (x : M) : gl g (pr M i ε x) = pr N i ε (gl g x) := by
  rw [pr_apply, pr_apply, map_smul, map_add, map_smul, gl_sg, gl_ea]

theorem gl_d (x : M) : gl g (M.differential x) = N.differential (gl g x) := (differential_closedHom g x).symm

theorem sg_cone (x : M) (y : N) : sg (cone g) ((x, y) : M × N) = ((-sg M x, sg N y) : M × N) := by
  let F : M × N →ₗ[ℂ] M × N := sg (cone g)
  suffices h : F = (-(sg M)).prodMap (sg N) from LinearMap.congr_fun h (x, y)
  refine LinearMap.prod_ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun y => ?_)
  · refine ext_gr M (F := F.comp (LinearMap.inl ℂ M N)) (G := ((-(sg M)).prodMap (sg N)).comp (LinearMap.inl ℂ M N)) (fun n x hx => ?_) x
    have h1 : ((x, 0) : M × N) ∈ (cone g).grading (n - 1) := by
      rw [cone_grading]; exact ⟨by rw [sub_add_cancel]; exact hx, Submodule.zero_mem _⟩
    refine (sg_of (cone g) h1).trans ?_
    show (((n - 1).negOnePow : ℤˣ) : ℤ) • ((x, 0) : M × N) = (-sg M x, sg N 0)
    rw [sg_of M hx, map_zero, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul, Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero]
  · refine ext_gr N (F := F.comp (LinearMap.inr ℂ M N)) (G := ((-(sg M)).prodMap (sg N)).comp (LinearMap.inr ℂ M N)) (fun n y hy => ?_) y
    have h1 : ((0, y) : M × N) ∈ (cone g).grading n := by
      rw [cone_grading]; exact ⟨Submodule.zero_mem _, hy⟩
    refine (sg_of (cone g) h1).trans ?_
    show ((n.negOnePow : ℤˣ) : ℤ) • ((0, y) : M × N) = (-sg M 0, sg N y)
    rw [sg_of N hy, map_zero, neg_zero, Prod.smul_mk, smul_zero]

theorem pr_cone (x : M) (y : N) : pr (cone g) i ε ((x, y) : M × N) = ((pr M i (-ε) x, pr N i ε y) : M × N) := by
  have h1 : ea (cone g) i ((x, y) : M × N) = ((ea M i x, ea N i y) : M × N) := rfl
  rw [pr_apply, h1, sg_cone, pr_apply, pr_apply]
  refine Prod.ext ?_ ?_
  · show (1 / 2 : ℂ) • (ea M i x + ε • -sg M (ea M i x)) = _
    rw [smul_neg, neg_smul]
  · rfl

end Closed

/-- the dimension of the part of the cohomology of the parity `ε` at the node `i` -/
noncomputable def hd (M : Mdl (gam Q)) (i : Q) (ε : ℂ) : ℕ := Module.finrank ℂ (Hq M.differential (pr M i ε))

/-- **the Euler characteristic at the node `i`**: `dim H^even(M) e_i - dim H^odd(M) e_i` -/
noncomputable def chi (i : Q) (M : Mdl (gam Q)) : ℤ := (hd M i 1 : ℤ) - hd M i (-1)

theorem finHq {M : Mdl (gam Q)} (hM : FinCoh (gam Q) (Hof M)) (p : M →ₗ[ℂ] M) : Module.Finite ℂ (Hq M.differential p) :=
  have : Module.Finite ℂ (LinearMap.ker M.differential ⧸ (LinearMap.range M.differential).comap (LinearMap.ker M.differential).subtype) := hM
  fin_Hq p

theorem chi_cone (i : Q) {M N : Mdl (gam Q)} (g : Cl M N) (hM : FinCoh (gam Q) (Hof M)) (hN : FinCoh (gam Q) (Hof N)) : chi i N = chi i M + chi i (cone g) := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℕ, ∀ ε, r ε = Module.finrank ℂ (LinearMap.range (cmap (gl g) (gl_d g) (gl_pr g i ε))) := ⟨_, fun _ => rfl⟩
  have key (ε : ℂ) (hε : ε * ε = 1) : hd (cone g) i ε + r ε + r (-ε) = hd N i ε + hd M i (-ε) := by
    have := finHq hM (pr M i (-ε))
    have := finHq hN (pr N i ε)
    have := finHq (cone_fin g hM hN) (pr (cone g) i ε)
    rw [hr, hr]
    exact cone_count (rl M i hε) (rl N i hε) (gl g) (gl_d g) (gl_pr g i ε) (gl_pr g i (-ε)) (D := (cone g).differential) (P := pr (cone g) i ε)
      (fun x y => cone_differential_apply g (x, y)) (pr_cone g i ε)
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [neg_neg] at k2
  unfold chi
  omega

/-- the dimensions of the parts of the cohomology do not grow along an isomorphism of the homotopy category -/
theorem hd_le {M N : Mdl (gam Q)} (hN : FinCoh (gam Q) (Hof N)) (e : Hof M ≅ Hof N) (i : Q) (ε : ℂ) : hd M i ε ≤ hd N i ε := by
  obtain ⟨a, ha⟩ := rep e.hom
  obtain ⟨b, hb⟩ := rep e.inv
  have h1 : Hm (a ≫ b) = Hm (𝟙 _) := by
    refine ((dgClosedToHomotopy ℂ).map_comp _ _).trans ?_
    rw [ha, hb, e.hom_inv_id]; exact ((dgClosedToHomotopy ℂ).map_id _).symm
  have := finHq hN (pr N i ε)
  refine LinearMap.finrank_le_finrank_of_injective (f := cmap (gl a) (gl_d a) (gl_pr a i ε)) ((injective_iff_map_eq_zero _).2 fun c hc' => ?_)
  obtain ⟨x, hx, rfl⟩ := hc_ind c
  obtain ⟨w, hw⟩ := (hc_zero _).1 (show hc (gl a x) _ = 0 from hc')
  obtain ⟨y, hy⟩ := hm_eq h1 hx.1
  rw [closedHom_comp, closedHom_id, LinearMap.comp_apply, LinearMap.id_apply] at hy
  refine (hc_zero hx).2 ⟨closedHom b w - y, ?_⟩
  rw [map_sub, differential_closedHom, hw, sub_eq_iff_eq_add]; exact hy

theorem chi_iso {M N : Mdl (gam Q)} (hM : FinCoh (gam Q) (Hof M)) (hN : FinCoh (gam Q) (Hof N)) (e : Hof M ≅ Hof N) (i : Q) : chi i M = chi i N := by
  unfold chi
  rw [le_antisymm (hd_le hN e i 1) (hd_le hM e.symm i 1), le_antisymm (hd_le hN e i (-1)) (hd_le hM e.symm i (-1))]

theorem chi_simple [DecidableEq Q] {i j : Q} {M : Mdl (gam Q)} (hM : IsSm j M) : chi i M = if i = j then 1 else 0 := by
  have fi := fun p => finHq (fin_of_isSm hM) p
  obtain ⟨x, hx0, hx, hxn, hl, y0, hy0⟩ := hM
  have hs : sg M x = x := by rw [sg_of M hx0, Int.negOnePow_zero]; exact one_smul _ _
  have hse : sg M (ea M i x) = ea M i x := by rw [← ea_sg, hs]
  have hm : pr M i (-1) x = 0 := by rw [pr_apply, hse, neg_smul, one_smul, add_neg_cancel, smul_zero]
  have hp : pr M i 1 x = ea M i x := by
    rw [pr_apply, hse, one_smul, ← two_smul ℂ, smul_smul]; norm_num
  have h1 : hd M i (-1) = 0 := by
    have := fi (pr M i (-1))
    refine Module.finrank_zero_iff.2 ⟨fun a b => ?_⟩
    have key : ∀ a : Hq M.differential (pr M i (-1)), a = 0 := fun a => by
      obtain ⟨z, hz, rfl⟩ := hc_ind a
      obtain ⟨c, y, hy⟩ := hl z hz.1
      refine (hc_zero hz).2 ⟨pr M i 1 y, ?_⟩
      have h2 := (rl M i (ε := 1) (by norm_num)).qd y
      rw [← h2, ← hz.2, hy, map_add, map_smul, hm, smul_zero, zero_add]
    rw [key a, key b]
  have hl' : ∀ z ∈ Zs M.differential (pr M i 1), ∃ (c : ℂ) (y : M), z = c • ea M i x + M.differential y := fun z hz => by
    obtain ⟨c, y, hy⟩ := hl z hz.1
    refine ⟨c, pr M i (-1) y, ?_⟩
    have h2 := (rl M i (ε := 1) (by norm_num)).pd y
    rw [← h2, ← hp, ← map_smul, ← map_add, ← hy, hz.2]
  unfold chi
  rw [h1]
  split_ifs with hij
  · subst hij
    have hz : ea M i x ∈ Zs M.differential (pr M i 1) := by
      refine ⟨by rw [← ea_d, hx, map_zero], ?_⟩
      rw [← hp]; exact (rl M i (ε := 1) (by norm_num)).pp x
    have h2 : hd M i 1 = 1 := by
      refine finrank_eq_one (hc _ hz) (fun h => ?_) fun a => ?_
      · obtain ⟨y, hy⟩ := (hc_zero hz).1 h
        exact hxn (y - y0) (by rw [map_sub, hy]; exact sub_eq_of_eq_add hy0)
      · obtain ⟨z, hz', rfl⟩ := hc_ind a
        obtain ⟨c, y, hy⟩ := hl' z hz'
        exact ⟨c, (hc_eq (Submodule.smul_mem _ c hz) hz').2 ⟨-y, by rw [hy, map_neg]; abel⟩⟩
    rw [h2]; rfl
  · have h3 : ∃ w, M.differential w = ea M i x := by
      refine ⟨-(op (ei i) • y0), ?_⟩
      have h4 : op (ei i) • op (ei j) • x = 0 := by rw [← mul_smul, ← op_mul, ei_ne (Ne.symm hij)]; exact op0 M x
      rw [hy0, smul_add] at h4
      rw [map_neg, d_op]; exact (eq_neg_of_add_eq_zero_left h4).symm
    obtain ⟨w, hw⟩ := h3
    have h2 : hd M i 1 = 0 := by
      have := fi (pr M i 1)
      refine Module.finrank_zero_iff.2 ⟨fun a b => ?_⟩
      have key : ∀ a : Hq M.differential (pr M i 1), a = 0 := fun a => by
        obtain ⟨z, hz, rfl⟩ := hc_ind a
        obtain ⟨c, y, hy⟩ := hl' z hz
        exact (hc_zero hz).2 ⟨c • w + y, by rw [map_add, map_smul, hw, hy]⟩
      rw [key a, key b]
    rw [h2]; rfl

end Quiver

end K0FREE

end

section

namespace K0FREE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG SIMPLES

section Cat

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- the relation of a distinguished triangle in `K_0` -/
theorem cls_add : IsAddG (cls : C → K0 C) := fun t ht => by
  have h1 : (QuotientAddGroup.mk (FreeAbelianGroup.of t.obj₂ - FreeAbelianGroup.of t.obj₁ - FreeAbelianGroup.of t.obj₃) : K0 C) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨t, ht, rfl⟩)
  have h2 : cls t.obj₂ - cls t.obj₁ - cls t.obj₃ = (0 : K0 C) := h1
  rw [sub_sub, sub_eq_zero] at h2; exact h2

/-- the homomorphism `K_0(C) → G` of an additive function -/
def lft {G : Type w} [AddCommGroup G] {f : C → G} (hf : IsAddG f) : K0 C →+ G :=
  QuotientAddGroup.lift (Rel C) (FreeAbelianGroup.lift f) ((AddSubgroup.closure_le _).2 (by
    rintro _ ⟨t, ht, rfl⟩
    show FreeAbelianGroup.lift f _ = 0
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hf t ht]; abel))

theorem lft_cls {G : Type w} [AddCommGroup G] {f : C → G} (hf : IsAddG f) (X : C) : lft hf (cls X) = f X :=
  FreeAbelianGroup.lift_apply_of f X

/-- two homomorphisms that agree on the classes are equal -/
theorem k0_ext {G : Type w} [AddCommGroup G] {φ ψ : K0 C →+ G} (h : ∀ X, φ (cls X) = ψ (cls X)) : φ = ψ := by
  refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift.symm.injective (funext fun X => ?_))
  exact h X

/-- a homomorphism of `K_0` gives an additive function -/
theorem hom_add {G : Type w} [AddCommGroup G] (φ : K0 C →+ G) : IsAddG (fun X : C => φ (cls X)) := fun t ht => by
  show φ _ = φ _ + φ _
  rw [cls_add t ht, map_add]

variable {B : Type} [Fintype B] [DecidableEq B] {S : B → C} {χ : B → C → ℤ} (hχ : ∀ i, IsAddG (χ i)) (h1 : ∀ i j, χ i (S j) = if i = j then 1 else 0)

include hχ h1

/-- the additive function with given values on the `S_i` -/
theorem ex_f {G : Type w} [AddCommGroup G] (g : B → G) : IsAddG (fun X : C => ∑ i, χ i X • g i) ∧ ∀ j, (∑ i, χ i (S j) • g i) = g j := by
  refine ⟨fun t ht => ?_, fun j => ?_⟩
  · show ∑ i, χ i t.obj₂ • g i = ∑ i, χ i t.obj₁ • g i + ∑ i, χ i t.obj₃ • g i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hχ i t ht, add_smul]
  · rw [Finset.sum_eq_single j (fun i _ hi => by rw [h1, ite_eq_right hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), h1, ite_eq_left rfl, one_smul]

theorem ex_un {G : Type w} [AddCommGroup G] (hG : ∀ f : C → G, IsAddG f → (∀ i, f (S i) = 0) → ∀ X, f X = 0) (g : B → G) : ∃! f : C → G, IsAddG f ∧ ∀ i, f (S i) = g i := by
  obtain ⟨a, b⟩ := ex_f hχ h1 g
  refine ⟨_, ⟨a, b⟩, fun f ⟨hf, hf'⟩ => funext fun X => ?_⟩
  refine sub_eq_zero.1 (hG (fun X => f X - ∑ i, χ i X • g i) (fun t ht => ?_) (fun i => ?_) X)
  · show f t.obj₂ - _ = (f t.obj₁ - _) + (f t.obj₃ - _)
    rw [hf t ht, show ∑ i, χ i t.obj₂ • g i = ∑ i, χ i t.obj₁ • g i + ∑ i, χ i t.obj₃ • g i from a t ht]; abel
  · show f (S i) - ∑ k, χ k (S i) • g k = 0
    rw [hf', b, sub_self]

theorem basis (hG : ∀ (G : Type u) [AddCommGroup G] (f : C → G), IsAddG f → (∀ i, f (S i) = 0) → ∀ X, f X = 0) (hC : ∀ f : C → ℂ, IsAddG f → (∀ i, f (S i) = 0) → ∀ X, f X = 0) : IsK0Basis S := by
  have huC := fun g => ex_un hχ h1 hC g
  refine ⟨?_, fun G _ g => ex_un hχ h1 (hG G) g, ⟨fun Z Z' h => Subtype.ext ?_, fun g => ?_⟩, ⟨fun φ ψ h => k0_ext fun X => ?_, fun g => ?_⟩⟩
  · let φ : K0 C →+ (B → ℤ) := AddMonoidHom.pi fun i => lft (hχ i)
    have hφ (X : C) (i : B) : φ (cls X) i = χ i X := lft_cls (hχ i) X
    let ψ : (B → ℤ) →+ K0 C := ∑ i, ((zmultiplesHom (K0 C)) (cls (S i))).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i)
    have hψ (v : B → ℤ) : ψ v = ∑ i, v i • cls (S i) := by
      show (∑ i, _ : (B → ℤ) →+ K0 C) v = _
      rw [AddMonoidHom.finsetSum_apply]; rfl
    have h2 : ψ.comp φ = AddMonoidHom.id _ := k0_ext fun X => by
      obtain ⟨a, b⟩ := ex_f hχ h1 (fun i => (cls (S i) : K0 C))
      have h3 := (ex_un hχ h1 (hG (K0 C)) fun i => cls (S i)).unique ⟨a, b⟩ ⟨cls_add, fun _ => rfl⟩
      show ψ (φ (cls X)) = cls X
      rw [hψ]
      exact (Finset.sum_congr rfl fun i _ => by rw [hφ]).trans (congrFun h3 X)
    have h4 : φ.comp ψ = AddMonoidHom.id _ := by
      refine AddMonoidHom.ext fun v => funext fun i => ?_
      show φ (ψ v) i = v i
      rw [hψ, map_sum, Finset.sum_apply]
      have h5 (j : B) : φ (v j • cls (S j)) i = v j * (if i = j then 1 else 0) := by
        rw [map_zsmul, Pi.smul_apply, hφ, h1, smul_eq_mul]
      rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
    let e : K0 C ≃+ (B → ℤ) := AddMonoidHom.toAddEquiv φ ψ h2 h4
    refine ⟨Module.Basis.ofEquivFun e.toIntLinearEquiv, fun i => ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    show ψ (Pi.single i 1) = _
    rw [hψ, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
  · exact (huC fun i => Z.1 (S i)).unique ⟨isAddG_of Z.2, fun _ => rfl⟩ ⟨isAddG_of Z'.2, fun i => (congrFun h i).symm⟩
  · obtain ⟨f, ⟨hf, hf'⟩, -⟩ := huC g
    exact ⟨⟨f, hf⟩, funext hf'⟩
  · exact congrFun ((huC fun i => φ (cls (S i))).unique ⟨hom_add φ, fun _ => rfl⟩ ⟨hom_add ψ, fun i => (congrFun h i).symm⟩) X
  · obtain ⟨f, ⟨hf, hf'⟩, -⟩ := huC g
    exact ⟨lft hf, funext fun i => (lft_cls hf _).trans (hf' i)⟩

end Cat

section Gen

universe w

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

theorem isAddG_D {G : Type w} [AddCommGroup G] (F : Mdl h → G) (hi : ∀ M N : Mdl h, FinCoh h (Hof M) → FinCoh h (Hof N) → (Hof M ≅ Hof N) → F M = F N)
    (hc : ∀ (M N : Mdl h) (g : Cl M N), FinCoh h (Hof M) → FinCoh h (Hof N) → F N = F M + F (cone g)) : IsAddG (fun E : D h => F E.obj.obj) := fun t ht => by
  have h2 := (FinCoh h ⊓ KProj h).ι.map_distinguished t ht
  obtain ⟨g, hg⟩ := rep (M := t.obj₁.obj.obj) (N := t.obj₂.obj.obj) ((FinCoh h ⊓ KProj h).ι.map t.mor₁)
  have e : t.obj₃.obj ≅ Hof (cone g) := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h2 (coneTriangle_distinguished g) (Iso.refl _) (Iso.refl _) (by
    show (FinCoh h ⊓ KProj h).ι.map t.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ Hm g
    rw [← hg]; exact (Category.comp_id _).trans (Category.id_comp _).symm))
  have f1 := t.obj₁.property.1
  have f2 := t.obj₂.property.1
  show F t.obj₂.obj.obj = F t.obj₁.obj.obj + F t.obj₃.obj.obj
  rw [hc _ _ g f1 f2, hi t.obj₃.obj.obj (cone g) t.obj₃.property.1 (cone_fin g f1 f2) e]

end Gen

section Quiver

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the Euler characteristic at the node `i` on `D` -/
noncomputable def chiD (i : Q) (E : DQ Q) : ℤ := chi i E.obj.obj

theorem chiD_add (i : Q) : IsAddG (chiD (Q := Q) i) :=
  isAddG_D (h := gam Q) (chi i) (fun M N hM hN e => chi_iso hM hN e i) fun M N g hM hN => chi_cone i g hM hN

theorem chiD_simple [DecidableEq Q] {i j : Q} {S : DQ Q} (hS : IsSimpleAt j S) : chiD i S = if i = j then 1 else 0 := chi_simple hS

theorem basis_D (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (S : Q → DQ Q) (hS : IsSimples S) : IsK0Basis S := by
  classical
  exact basis (S := S) (χ := chiD) chiD_add (fun i j => chiD_simple (hS j)) (fun G _ f hf h0 => k0gen hQ S hS G f hf h0) (fun f hf h0 => k0gen hQ S hS ℂ f hf h0)

end Quiver

end K0FREE

end

theorem K0FREE.unitProof_K0FREE : K0FREE.UNIT_K0FREE := by
  refine ⟨fun B _ _ _ => ?_, fun B _ _ _ hQ S hS => K0FREE.basis_D hQ S hS, fun B W _ _ M _ _ cs _ _ hO => ⟨⟨fun i => SIMPLES.So B i, fun i => SIMPLES.isSimpleAt_So i⟩, fun S hS => K0FREE.basis_D (SIMPLES.orient_no_circle cs hO) S hS⟩⟩
  classical
  exact ⟨K0FREE.chiD, K0FREE.chiD_add, fun i S hS => (K0FREE.chiD_simple hS).trans (ite_eq_left rfl), fun i j S hij hS => (K0FREE.chiD_simple hS).trans (ite_eq_right hij)⟩
