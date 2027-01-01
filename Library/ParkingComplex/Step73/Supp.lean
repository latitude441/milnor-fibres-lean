/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# Supports of roots and components

HAND PROOF. (1) `root_support_iff`: a root `b` has its coordinates in `J` exactly when its reflection is in `W_J`. If the coordinates are in `J`, the
reflection fixes each vector orthogonal to the `α_j`, `j ∈ J`, so it is in `W_J` by `stab_perp`. If it is in `W_J`, then `s_b b - b = -2b` is a
combination of the `α_j`. (2) A simple root in a subgroup is canonical: if `α_i` is a positive combination of two positive roots, both have support
`{i}`, so both are `α_i`. (3) Different components of the roots of a subgroup are orthogonal: a component is closed under roots that are not
orthogonal to one of its elements and is minimal, so two components with roots that are not orthogonal have a common part, which is again closed, and
they are equal. (4) The support of a root is connected in the Coxeter graph (`root_support_connected`). By descent for positive roots, `b` differs
from `s_i b` only in the coordinate at `i`. If this coordinate of `s_i b` is not `0`, the supports are equal. If it is `0`, then `B(α_i, s_i b) < 0`,
so some node of the support of `s_i b` is a neighbour of `i`, and the support stays connected when `i` is added.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.Supp

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem root_support_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B) (b : B →₀ ℝ)
    (hb : b ∈ roots cs) :
    (∀ i, i ∉ J → b i = 0) ↔ b ∈ rootsIn cs (parabolic cs J) := by
  rw [RootApi.mem_rootsIn_iff]
  constructor
  · intro hsupp
    refine ⟨hb, (F49.stab_perp cs J _).1 fun x hx => ?_⟩
    rw [RootApi.rootRefl_fix_iff cs hb, RootApi.form_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ J
    · rw [hx i hi, mul_zero]
    · rw [hsupp i hi, zero_mul]
  · rintro ⟨-, hP⟩
    have h := RootApi.parabolic_sub_mem_span cs J hP b
    rw [RootApi.rootRefl_self cs hb] at h
    have h2 : b = (-(1 / 2 : ℝ)) • (-b - b) := by
      ext i
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.neg_apply, smul_eq_mul]
      ring
    have h3 : b ∈ Submodule.span ℝ (simpleRoot '' J) := by
      rw [h2]
      exact Submodule.smul_mem _ _ h
    exact (RootApi.mem_span_simpleRoot_iff J b).1 h3

theorem simple_mem_canonSimple [Finite W] (cs : CoxeterSystem M W) (P : Subgroup W) (i : B)
    (hi : simpleRoot i ∈ rootsIn cs P) :
    simpleRoot i ∈ canonSimple cs P := by
  classical
  refine ⟨hi, ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => ?_⟩, ?_⟩
  · rw [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rintro ⟨c, d, -, -, hc, hd, hci, -, x, y, hx, hy, he⟩
    have hcs : ∀ j, j ≠ i → c j = 0 := by
      intro j hj
      have h1 : (simpleRoot i : B →₀ ℝ) j = x * c j + y * d j := by
        rw [he, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [simpleRoot, Finsupp.single_apply, if_neg (Ne.symm hj)] at h1
      have hxc : 0 ≤ x * c j := mul_nonneg hx.le (hc.2 j)
      have hyd : 0 ≤ y * d j := mul_nonneg hy.le (hd.2 j)
      have hxc0 : x * c j = 0 := by linarith
      rcases mul_eq_zero.mp hxc0 with h | h
      · exact absurd h hx.ne'
      · exact h
    exact hci (RootApi.eq_simpleRoot_of_support cs hc i hcs)

theorem rootComponent_orth (cs : CoxeterSystem M W) (P : Subgroup W) (C C' : Set (B →₀ ℝ))
    (hC : IsRootComponent cs P C) (hC' : IsRootComponent cs P C') (hne : C ≠ C')
    (b c : B →₀ ℝ) (hb : b ∈ C) (hc : c ∈ C') :
    F16.CoxeterMatrix.geometricForm M b c = 0 := by
  by_contra hbc
  obtain ⟨-, hCsub, hCcl, hCmin⟩ := hC
  obtain ⟨-, hC'sub, hC'cl, hC'min⟩ := hC'
  have hcC : c ∈ C := hCcl b hb c (hC'sub hc) hbc
  have h1 : C ∩ C' = C := hCmin (C ∩ C') Set.inter_subset_left ⟨c, hcC, hc⟩
    (fun b' hb' c' hc' h => ⟨hc', hC'cl b' hb'.2 c' (hCsub hc') h⟩)
  have h2 : C ∩ C' = C' := hC'min (C ∩ C') Set.inter_subset_right ⟨c, hcC, hc⟩
    (fun b' hb' c' hc' h => ⟨hCcl b' hb'.1 c' (hC'sub hc') h, hc'⟩)
  exact hne (h1.symm.trans h2)

theorem supp_neg_eq (b : B →₀ ℝ) : {i | (-b) i ≠ 0} = {i | b i ≠ 0} := by
  ext i
  simp only [Set.mem_setOf_eq, Finsupp.neg_apply, neg_ne_zero]

theorem supp_simpleRoot (i : B) : {j | (simpleRoot i : B →₀ ℝ) j ≠ 0} = {i} := by
  classical
  ext j
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, simpleRoot, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]; simp only [ne_eq, not_true_eq_false, false_iff]; exact Ne.symm h

theorem induce_singleton_preconnected (i : B) : ((coxeterGraph M).induce {i}).Preconnected :=
  SimpleGraph.Preconnected.of_subsingleton

theorem supp_connected_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ b ∈ positiveRoots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected := by
  classical
  refine RootApi.posRoot_induction cs _ ?_ ?_
  · intro i
    rw [supp_simpleRoot]
    exact SimpleGraph.Connected.of_subsingleton
  · intro b hb i hbi hform hne ih
    set b' := F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b with hb'
    have hcoord : ∀ j, j ≠ i → b' j = b j := by
      intro j hj
      rw [hb', RootApi.simple_apply_coord, if_neg hj]
    by_cases hi : b' i = 0
    ·
      have hS : {j | b j ≠ 0} = {j | b' j ≠ 0} ∪ {i} := by
        ext j
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
        by_cases hj : j = i
        · subst hj
          simp only [or_true, iff_true]
          exact hbi.ne'
        · rw [hcoord j hj]
          simp [hj]
      have hii : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
        RootApi.form_root_self cs (F16.Glue.simpleRoot_mem_roots cs i)
      have hneg : F16.CoxeterMatrix.geometricForm M (simpleRoot i) b' < 0 := by
        rw [hb', F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, hii, smul_eq_mul]
        linarith
      rw [RootApi.form_simpleRoot_eq_sum] at hneg
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneg.ne
      have hb'j : b' j ≠ 0 := left_ne_zero_of_mul hj
      have hfj : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≠ 0 :=
        right_ne_zero_of_mul hj
      have hji : j ≠ i := by
        rintro rfl
        exact hb'j hi
      have hM : M i j ≠ 2 := fun h => hfj ((RootApi.form_simpleRoot_eq_zero_iff i j (Ne.symm hji)).2 h)
      have hadj : (coxeterGraph M).Adj j i := (SimpleGraph.fromRel_adj _ j i).2 ⟨hji, Or.inr hM⟩
      rw [hS]
      exact SimpleGraph.connected_induce_union ih.preconnected (induce_singleton_preconnected i)
        (show j ∈ {j | b' j ≠ 0} from hb'j) (Set.mem_singleton i) hadj
    · have hS : {j | b j ≠ 0} = {j | b' j ≠ 0} := by
        ext j
        simp only [Set.mem_setOf_eq]
        by_cases hj : j = i
        · subst hj
          exact ⟨fun _ => hi, fun _ => hbi.ne'⟩
        · rw [hcoord j hj]
      rw [hS]
      exact ih

theorem root_support_connected [Fintype B] [Finite W] (cs : CoxeterSystem M W) (b : B →₀ ℝ) (hb : b ∈ roots cs) :
    ((coxeterGraph M).induce {i | b i ≠ 0}).Connected := by
  rcases RootApi.pos_or_neg_mem_positiveRoots cs hb with h | h
  · exact supp_connected_pos cs b h
  · rw [← supp_neg_eq b]
    exact supp_connected_pos cs (-b) h

end F73.Supp
