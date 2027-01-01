/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Par
public import Library.ParkingComplex.Step72.Lev
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step9.Main

@[expose] public section

/-!
# A bound for the fixed space of a product with a partial Coxeter element

HAND PROOF. Let `J` be a set of nodes, `c_J` the product of the simple reflections of `J`, the black ones first, and `r_1, ..., r_k` roots. The
theorem says that the fixed space of `t_(r_1) ... t_(r_k) c_J` has dimension at most `n - |J| + k`. Multiplication with one reflection changes the
reflection length by at most `1`, so `ℓ_T(c_J) ≤ ℓ_T(t_(r_1) ... t_(r_k) c_J) + k`. The fixed space of `c_J` is the space orthogonal to the `α_j`, `j
∈ J`, of dimension `n - |J|`; so `ℓ_T(c_J) = |J|` by Carter's formula. The same formula for the product gives the bound.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.Carter

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem finrank_fix_le [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B)
    (l : List (B →₀ ℝ)) (hl : ∀ r ∈ l, r ∈ roots cs) :
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1)) ≤
      Fintype.card B - J.card + l.length := by
  classical
  have key : ∀ (l : List (B →₀ ℝ)), (∀ r ∈ l, r ∈ roots cs) → ∀ v : W,
      F9.reflLength cs v ≤ F9.reflLength cs ((l.map (rootRefl cs)).prod * v) + l.length := by
    intro l
    induction l with
    | nil => intro _ v; simp
    | cons r l ih =>
      intro hl v
      have hr : r ∈ roots cs := hl r (List.mem_cons_self ..)
      have h1 := ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')) v
      have h2 := F9.Carter.reflLength_mul_le cs (F48.RootApi.isReflection_rootRefl cs hr)
        (rootRefl cs r * ((l.map (rootRefl cs)).prod * v))
      have h3 : rootRefl cs r * (rootRefl cs r * ((l.map (rootRefl cs)).prod * v)) =
          (l.map (rootRefl cs)).prod * v := by
        rw [← mul_assoc, F48.RootApi.rootRefl_mul_self cs hr, one_mul]
      rw [h3] at h2
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
      omega
  have hz := F9.carter_reflLength_add_finrank_ker cs
    ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false))
  have hcC := F9.carter_reflLength_add_finrank_ker cs (prodOn cs χ J true * prodOn cs χ J false)
  have hker : LinearMap.ker (F9.CoxeterSystem.geometricRepresentation cs
      (prodOn cs χ J true * prodOn cs χ J false) - LinearMap.id) =
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) : Submodule ℝ (B →₀ ℝ)) := by
    ext v
    rw [LinearMap.mem_ker, Prim.mem_perp_iff, ← Par.cox_on_fix cs χ J v, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    rfl
  rw [hker, Lev.finrank_perp cs J] at hcC
  have hJ : J.card ≤ Fintype.card B := Finset.card_le_univ J
  have hk := key l hl (prodOn cs χ J true * prodOn cs χ J false)
  have hz' : F9.reflLength cs ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) +
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1)) = Fintype.card B := hz
  omega

end F72.Carter
