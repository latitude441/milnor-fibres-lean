/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Time
public import Library.ParkingComplex.Step72.Carter
public import Library.ParkingComplex.Step72.Par
public import Library.ParkingComplex.Step72.Points
public import Library.ParkingComplex.Step48.RootApi

@[expose] public section

/-!
# The fixed space of the positive part of a face

HAND PROOF. Let `J` be a set of nodes, `c_J` its Coxeter element, and `r_1, ..., r_k` different positive roots with coordinates in `J`, pairwise
compatible and in the order of rising levels. The theorem `pos_face_fix_on` says that the fixed space of `t_(r_1) ... t_(r_k) c_J` is the sum of the
space `S` orthogonal to the `α_j`, `j ∈ J`, and the span of the `x_(r_i)`, and has dimension `n - |J| + k`. (1) Compatible roots in this order have
`B(r_i, x_(r_j)) = 0` for `i < j` (`Time.time_orth`). (2) `c_J` fixes `S`, and so do the reflections. `c_J x_r = x_r - r` by `Par.coxOn_xv`, and the
product of the reflections sends `x_r - r` back to `x_r`: the reflections after `r` fix `x_r - r`, the reflection of `r` adds `r`, because `B(r, x_r)
= 1/2`, and the ones before fix `x_r`. So the sum is in the fixed space. (3) The `x_r` are independent modulo `S`, by the same products, so the sum
has dimension `n - |J| + k`. (4) The fixed space is not larger, by the bound of the file `Carter`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.PosFace

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem list_fix_of_orth (cs : CoxeterSystem M W) (l : List (B →₀ ℝ)) (hroot : ∀ r ∈ l, r ∈ roots cs)
    (v : B →₀ ℝ) (hv : ∀ r ∈ l, F16.CoxeterMatrix.geometricForm M r v = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (l.map (rootRefl cs)).prod v = v := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      ih (fun r hr => hroot r (List.mem_cons.mpr (Or.inr hr))) (fun r hr => hv r (List.mem_cons.mpr (Or.inr hr))),
      F48.RootApi.rootRefl_apply cs (hroot a (List.mem_cons.mpr (Or.inl rfl))),
      hv a (List.mem_cons.mpr (Or.inl rfl)), mul_zero, zero_smul, sub_zero]

theorem list_xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (l : List (B →₀ ℝ))
    (hroot : ∀ r ∈ l, r ∈ roots cs)
    (hpw : l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0)) :
    ∀ r ∈ l, F16.CoxeterSystem.geometricRepresentation cs (l.map (rootRefl cs)).prod (xv χ r - r) = xv χ r := by
  induction l with
  | nil => intro r hr; simp at hr
  | cons a l ih =>
    intro r hr
    rw [List.pairwise_cons] at hpw
    have hroot' : ∀ r ∈ l, r ∈ roots cs := fun r hr => hroot r (List.mem_cons.mpr (Or.inr hr))
    have ha : a ∈ roots cs := hroot a (List.mem_cons.mpr (Or.inl rfl))
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
    rcases List.mem_cons.mp hr with h | hr'
    · rw [h]
      have hfix : ∀ r' ∈ l, F16.CoxeterMatrix.geometricForm M r' (xv χ a - a) = 0 := by
        intro r' hr'
        have h1 := F72.Points.form_xv_add cs χ r' a
        have h2 := hpw.1 r' hr'
        rw [F16.Glue.geometricForm_comm (xv χ r') a] at h1
        rw [map_sub]
        linarith
      rw [list_fix_of_orth cs l hroot' _ hfix, F48.RootApi.rootRefl_apply cs ha]
      have h3 : F16.CoxeterMatrix.geometricForm M a (xv χ a - a) = -(1 / 2) := by
        rw [map_sub, F72.Points.form_self_xv, F48.RootApi.geometricForm_root_self cs ha]
        norm_num
      rw [h3, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul, sub_neg_eq_add, sub_add_cancel]
    · rw [ih hroot' hpw.2 r hr', F48.RootApi.rootRefl_apply cs ha, hpw.1 r hr', mul_zero, zero_smul, sub_zero]

theorem pairwise_form_xv [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) := by
  have hcompat : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Compat χ a b := by
    intro a ha b hb hab
    have hf := hface
    simp only [gammaC, Finset.mem_filter] at hf
    exact hf.2 a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) hab
  refine (hord.and (show l.Pairwise (· ≠ ·) from hl)).imp_of_mem ?_
  intro a b ha hb h
  obtain ⟨⟨p, q, hp, hpq, hq, hpa, hqb⟩, hne⟩ := h
  exact F72.Time.time_orth cs hirr χ a b p q (hpos a ha) (hpos b hb) hne (hcompat a ha b hb hne)
    (hcompat b hb a ha (Ne.symm hne)) hpa hqb hp hpq hq

theorem finrank_sup_span_xv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (S : Submodule ℝ (B →₀ ℝ))
    (l : List (B →₀ ℝ)) (hS : ∀ r ∈ l, ∀ v ∈ S, F16.CoxeterMatrix.geometricForm M r v = 0)
    (hpw : l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0))
    (hself : ∀ r ∈ l, F16.CoxeterMatrix.geometricForm M r (xv χ r) = 1 / 2) :
    Module.finrank ℝ ((S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}) : Submodule ℝ (B →₀ ℝ))) =
      Module.finrank ℝ S + l.length := by
  induction l with
  | nil =>
    have h0 : {r : B →₀ ℝ | r ∈ ([] : List (B →₀ ℝ))} = ∅ := by
      ext r
      simp
    rw [h0, Set.image_empty, Submodule.span_empty, sup_bot_eq, List.length_nil, add_zero]
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    have hmem : a ∈ a :: l := List.mem_cons.mpr (Or.inl rfl)
    have hset : xv χ '' {r | r ∈ a :: l} = insert (xv χ a) (xv χ '' {r | r ∈ l}) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext r
      simp [List.mem_cons]
    rw [hset, Submodule.span_insert, sup_left_comm]
    have hUa : S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}) ≤
        LinearMap.ker (F16.CoxeterMatrix.geometricForm M a) := by
      refine sup_le (fun v hv => LinearMap.mem_ker.mpr (hS a hmem v hv)) (Submodule.span_le.mpr ?_)
      rintro _ ⟨r, hr, rfl⟩
      exact LinearMap.mem_ker.mpr (hpw.1 r hr)
    have hTa : xv χ a ≠ 0 := by
      intro h
      have h1 := hself a hmem
      rw [h, map_zero] at h1
      norm_num at h1
    have hinf : (Submodule.span ℝ {xv χ a}) ⊓ (S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l})) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      have h := LinearMap.mem_ker.mp (hUa hx2)
      rw [map_smul, smul_eq_mul, hself a hmem] at h
      have hc : c = 0 := by linarith
      rw [hc, zero_smul]
      exact Submodule.zero_mem _
    have key := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {xv χ a})
      (S ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}))
    rw [hinf, finrank_span_singleton hTa] at key
    simp only [finrank_bot, add_zero] at key
    rw [key, ih (fun r hr => hS r (List.mem_cons.mpr (Or.inr hr))) hpw.2
      (fun r hr => hself r (List.mem_cons.mpr (Or.inr hr))), List.length_cons]
    omega

theorem perp_sup_span_le [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    ((⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) : Submodule ℝ (B →₀ ℝ)) ⊔
        Submodule.span ℝ (xv χ '' {r | r ∈ l}) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1) := by
  have hroot : ∀ r ∈ l, r ∈ roots cs := fun r hr => (hpos r hr).1
  have hpw := pairwise_form_xv cs hirr χ l hl hpos hface hord
  refine sup_le (fun v hv => ?_) (Submodule.span_le.mpr ?_)
  · have hv' := (Prim.mem_perp_iff J v).mp hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      F16.Glue.geometricRepresentation_mul_apply, (Par.cox_on_fix cs χ J v).mpr hv']
    exact list_fix_of_orth cs l hroot v (fun r hr => Prim.form_eq_zero_of_supp J r v (hsupp r hr) hv')
  · rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      F16.Glue.geometricRepresentation_mul_apply, Par.coxOn_xv cs χ J r (hsupp r hr)]
    exact list_xv_sub cs χ l hroot hpw r hr

theorem finrank_perp_sup_span [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    Module.finrank ℝ ((((⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) :
        Submodule ℝ (B →₀ ℝ)) ⊔ Submodule.span ℝ (xv χ '' {r | r ∈ l}) : Submodule ℝ (B →₀ ℝ))) =
      Fintype.card B - J.card + l.length := by
  have hpw := pairwise_form_xv cs hirr χ l hl hpos hface hord
  have hself : ∀ r ∈ l, F16.CoxeterMatrix.geometricForm M r (xv χ r) = 1 / 2 := by
    intro r hr
    rw [F72.Points.form_self_xv, F48.RootApi.geometricForm_root_self cs (hpos r hr).1]
    norm_num
  rw [finrank_sup_span_xv χ _ l (fun r hr v hv => Prim.form_eq_zero_of_supp J r v (hsupp r hr)
    ((Prim.mem_perp_iff J v).mp hv)) hpw hself, Lev.finrank_perp cs J]

theorem pos_face_fix_on [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1) =
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) ⊔
        Submodule.span ℝ (xv χ '' {r | r ∈ l}) ∧
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1)) =
      Fintype.card B - J.card + l.length := by
  have hA := perp_sup_span_le cs hirr χ J l hl hpos hsupp hface hord
  have hB := finrank_perp_sup_span cs hirr χ J l hl hpos hsupp hface hord
  have hC := Carter.finrank_fix_le cs χ J l (fun r hr => (hpos r hr).1)
  have heq := Submodule.eq_of_le_of_finrank_le hA (hC.trans hB.ge)
  refine ⟨heq.symm, ?_⟩
  rw [← heq]
  exact hB

end F72.PosFace
