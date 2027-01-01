/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Prim
public import Library.ParkingComplex.Step44.Bridge

@[expose] public section

/-!
# The Coxeter element of a set of nodes

HAND PROOF. Let `J` be a set of nodes and `c_J` the product of the black reflections of `J` followed by that of the white ones. (1) `cox_on_fix`: `c_J
v = v` exactly when `v` is orthogonal to all `α_j`, `j ∈ J`. The coordinates of `v - c_J v` determine these products, first for the white nodes, then
for the black ones. (2) So `1 - c_J` is injective on the vectors with coordinates only in `J`: a vector there that is orthogonal to these `α_j` is
orthogonal to itself. The space is finite-dimensional, so for `r` with coordinates in `J` exactly one such `x` has `x - c_J x = r`
(`exists_unique_xvOn`). (3) `t_par`: `x_r` and this `x` have the same products with the `α_i`, `i ∈ J`, because both are given by the same formula in
the coordinates of `r`. (4) So `x_r - x` is fixed by `c_J`, and `c_J x_r = x_r - r` (`coxOn_xv`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.Par

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem eq_zero_of_supp_perp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Finset B) (v : B →₀ ℝ)
    (hv : ∀ i, i ∉ J → v i = 0) (hperp : ∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) :
    v = 0 := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs v hne
  have h2 : F16.CoxeterMatrix.geometricForm M v v = 0 := Prim.form_eq_zero_of_supp J v v hv hperp
  linarith

theorem cox_on_fix (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) v = v ↔
      ∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  constructor
  · intro hv j hj
    have h := Prim.coxOn_coord cs χ J 0 v (by rw [hv, sub_self]) hj
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero, sub_zero, ite_self] at h
    linarith
  · intro hv
    have hfix : ∀ b, F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J b) v = v := by
      intro b
      rw [Prim.prodOn_apply, sub_eq_self]
      exact Finset.sum_eq_zero (fun k hk => by rw [hv k (Finset.mem_filter.mp hk).1, mul_zero, zero_smul])
    rw [F16.Glue.geometricRepresentation_mul_apply, hfix, hfix]

theorem exists_unique_xvOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B)
    (r : B →₀ ℝ) (hr : ∀ i, i ∉ J → r i = 0) :
    ∃! x : B →₀ ℝ, (∀ i, i ∉ J → x i = 0) ∧
      x - F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x = r := by
  classical
  let S : Submodule ℝ (B →₀ ℝ) := Finsupp.supported ℝ ℝ (↑J : Set B)
  have memS : ∀ v : B →₀ ℝ, v ∈ S ↔ ∀ i, i ∉ J → v i = 0 := fun v => by
    show v ∈ Finsupp.supported ℝ ℝ (↑J : Set B) ↔ _
    rw [Finsupp.mem_supported']
    simp
  have hb : ∀ (b : Bool) (v : B →₀ ℝ), v ∈ S →
      F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J b) v ∈ S := by
    intro b v hv
    rw [Prim.prodOn_apply]
    refine S.sub_mem hv (S.sum_mem fun k hk => S.smul_mem _ ?_)
    rw [memS]
    intro i hi
    have hki : k ≠ i := fun h => hi (h ▸ (Finset.mem_filter.mp hk).1)
    simp [simpleRoot, hki]
  set g := F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) with hgdef
  have hg : ∀ v ∈ S, g v ∈ S := by
    intro v hv
    rw [hgdef, F16.Glue.geometricRepresentation_mul_apply]
    exact hb _ _ (hb _ _ hv)
  let f : S →ₗ[ℝ] S := (LinearMap.id - g).restrict (fun v hv => S.sub_mem hv (hg v hv))
  have hf : ∀ x : S, ((f x : S) : B →₀ ℝ) = (x : B →₀ ℝ) - g x := fun x => rfl
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 : (a : B →₀ ℝ) - g a = (b : B →₀ ℝ) - g b := congrArg Subtype.val hab
    have hfix : g ((a : B →₀ ℝ) - b) = (a : B →₀ ℝ) - b := by
      rw [map_sub]
      exact (sub_eq_sub_iff_sub_eq_sub.mp h0).symm
    rw [hgdef, cox_on_fix] at hfix
    have hz := eq_zero_of_supp_perp cs J ((a : B →₀ ℝ) - b) ((memS _).mp (S.sub_mem a.2 b.2)) hfix
    exact Subtype.ext (sub_eq_zero.mp hz)
  obtain ⟨x, hx⟩ := ((@LinearMap.injective_iff_surjective ℝ S _ _ _ _ f).mp hinj) ⟨r, (memS r).mpr hr⟩
  refine ⟨x, ⟨(memS x).mp x.2, ?_⟩, ?_⟩
  · rw [← hf, hx]
  · rintro y ⟨hy, hyr⟩
    have hy' : f ⟨y, (memS y).mpr hy⟩ = f x := by
      apply Subtype.ext
      rw [hx]
      exact hyr
    exact congrArg Subtype.val (hinj hy')

theorem t_par [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (r x : B →₀ ℝ)
    (hx : ∀ i, i ∉ J → x i = 0)
    (hxJ : x - F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x = r) :
    ∀ i ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ r) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) x := by
  intro i hi
  have h1 := Prim.coxOn_coord cs χ J r x hxJ hi
  have h2 := Prim.coxOn_coord cs χ Finset.univ r (xv χ r) (F44.Bridge.xv_sub cs χ r) (Finset.mem_univ i)
  linarith

theorem coxOn_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (r : B →₀ ℝ)
    (hr : ∀ i, i ∉ J → r i = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) (xv χ r) = xv χ r - r := by
  obtain ⟨x, ⟨hxs, hxJ⟩, -⟩ := exists_unique_xvOn cs χ J r hr
  have ht := t_par cs χ J r x hxs hxJ
  have hfix : F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) (xv χ r - x) =
      xv χ r - x := by
    rw [cox_on_fix]
    intro j hj
    rw [map_sub, ht j hj, sub_self]
  have hx' : F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x = x - r := by
    rw [← hxJ]
    abel
  calc F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) (xv χ r)
      = F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) (xv χ r - x) +
          F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x := by
        rw [← map_add, sub_add_cancel]
    _ = (xv χ r - x) + (x - r) := by rw [hfix, hx']
    _ = xv χ r - r := by abel

end F72.Par
