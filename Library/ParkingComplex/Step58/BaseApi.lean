/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section

/-!
# The face of a set of negative simple roots of one colour

HAND PROOF. Let `J_0` be a set of nodes of one colour and `z` the product of its simple reflections. (1) By induction on the list of the nodes, `z v =
v - ∑_(i ∈ J_0) 2 B(α_i, v) α_i`, because simple roots of one colour are orthogonal; and `z² = 1`. (2) A formula for `B(α_j, x_a)` with `j` black: the
coordinate `a_j / 2` plus a sum over the white nodes. (3) The form is positive definite, so a vector orthogonal to all simple roots is `0`; and the
vector `y` with coordinates in a set of nodes for which `x - y` is orthogonal to the simple roots of this set is unique (`vJ_unique`): the difference
of two such vectors is orthogonal to itself. (4) The parabolic subgroup of the complement of `J_0` is the image of the smaller Coxeter group
(`iota_range`). (5) The vertices `(-α_i, x_(-α_i))`, `i ∈ J_0`, form a face, because negative simple roots are compatible in pairs (`sigma_mem_cpf`),
and by `stab_sigmaJ0` its stabiliser is the image of the smaller group, conjugated by `z` if the colour is white (`stab_sigma_iff`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace BaseApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The `s_J0` formula for a one-coloured nodup LIST: `σ((L.map s).prod) v = v - Σ_{i ∈ L} 2 B(α_i, v) α_i`. -/
theorem list_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    ∀ (L : List B), L.Nodup → (∀ i ∈ L, χ.colour i = b) → ∀ v : B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs (L.map cs.simple).prod v =
        v - (L.map fun i => (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i).sum
  | [], _, _, v => by
    simp only [List.map_nil, List.prod_nil, List.sum_nil, sub_zero,
      F16.Glue.geometricRepresentation_one_apply]
  | i :: L, hnd, hcol, v => by
    have hnd' := List.nodup_cons.mp hnd
    have hcolL : ∀ j ∈ L, χ.colour j = b := fun j hj => hcol j (List.mem_cons_of_mem i hj)
    have hci : χ.colour i = b := hcol i List.mem_cons_self
    have ih := list_apply cs χ b L hnd'.2 hcolL v
    have horth : F16.CoxeterMatrix.geometricForm M (simpleRoot i)
        ((L.map fun j => (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v) • simpleRoot j).sum) = 0 := by
      rw [map_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hij : i ≠ j := fun h => hnd'.1 (by rw [h]; exact hj)
      simp only [Function.comp_apply, map_smul, smul_eq_mul]
      rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hci.trans (hcolL j hj).symm),
        mul_zero]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [F16.Glue.geometricRepresentation_mul_apply, ih, F16.Glue.geometricRepresentation_simple_apply,
      map_sub, horth, sub_zero]
    abel

/-- The product of a one-coloured LIST of simple reflections is an involution (no `Nodup` needed). -/
theorem list_mul_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    ∀ (L : List B), (∀ i ∈ L, χ.colour i = b) →
      (L.map cs.simple).prod * (L.map cs.simple).prod = 1
  | [], _ => by simp
  | i :: L, hcol => by
    have hcolL : ∀ j ∈ L, χ.colour j = b := fun j hj => hcol j (List.mem_cons_of_mem i hj)
    have hci : χ.colour i = b := hcol i List.mem_cons_self
    have ih := list_mul_self cs χ b L hcolL
    have hc : Commute (L.map cs.simple).prod (cs.simple i) := by
      apply Commute.list_prod_left
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact χ.comm j i ((hcolL j hj).trans hci.symm)
    rw [List.map_cons, List.prod_cons, hc.mul_mul_mul_comm, cs.simple_mul_simple_self, ih, one_mul]

theorem form_sum (v x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F26.Glue.form_eq_sum (M := M) v x

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem zJ0_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (J0.toList.map cs.simple).prod v =
      v - ∑ i ∈ J0, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [list_apply cs χ b J0.toList (Finset.nodup_toList J0) (fun i hi => hJ0 i (Finset.mem_toList.mp hi)) v,
    Finset.sum_map_toList]

theorem zJ0_mul_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (J0.toList.map cs.simple).prod * (J0.toList.map cs.simple).prod = 1 := by
  exact list_mul_self cs χ b J0.toList (fun i hi => hJ0 i (Finset.mem_toList.mp hi))

theorem z_inv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹ = (if b then (1 : W) else (J0.toList.map cs.simple).prod) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact inv_eq_of_mul_eq_one_right (zJ0_mul_self cs χ J0 false hJ0)
  · simp

theorem form_xv_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) (j : B)
    (hj : χ.colour j = true) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ a) =
      a j / 2 + ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = false),
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot j) * a l := by
  have h2 := (F44.form_xv cs χ a).1
  have key : F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j)) (xv χ a) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ a) -
        ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = false),
          F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot j) * a l := by
    rw [F49.BaseApi.prod_apply16 cs χ false (simpleRoot j), map_sub, LinearMap.sub_apply, map_sum,
      LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h2 l (Finset.mem_filter.mp hl).2]
    ring
  have h1 := (F44.form_xv cs χ a).2 j hj
  rw [key] at h1
  linarith

theorem form_eq_zero [Finite W] (cs : CoxeterSystem M W) (y : B →₀ ℝ)
    (hy : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot k) y = 0) : y = 0 := by
  by_contra hy0
  have hpos := F16.Glue.geometricForm_pos cs y hy0
  have hz : ∑ k ∈ y.support, y k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) y = 0 :=
    Finset.sum_eq_zero (fun k _ => by rw [hy k, mul_zero])
  rw [form_sum y y, hz] at hpos
  exact lt_irrefl 0 hpos

theorem vJ_unique [Finite W] (cs : CoxeterSystem M W) {B' : Type} (e : B' → B) (he : Function.Injective e)
    (x : B →₀ ℝ) (y1 y2 : B' →₀ ℝ)
    (h1 : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k)) (x - Finsupp.mapDomain e y1) = 0)
    (h2 : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k)) (x - Finsupp.mapDomain e y2) = 0) :
    y1 = y2 := by
  classical
  have hed : Finsupp.mapDomain e (y1 - y2) =
      (x - Finsupp.mapDomain e y2) - (x - Finsupp.mapDomain e y1) := by
    rw [Finsupp.mapDomain_sub]
    abel
  have horth : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (Finsupp.mapDomain e (y1 - y2)) = 0 := by
    intro k
    rw [hed, map_sub, h1 k, h2 k, sub_zero]
  have hz : Finsupp.mapDomain e (y1 - y2) = 0 := by
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs _ hne
    have hzero : ∑ j ∈ (Finsupp.mapDomain e (y1 - y2)).support, (Finsupp.mapDomain e (y1 - y2)) j *
        F16.CoxeterMatrix.geometricForm M (simpleRoot j) (Finsupp.mapDomain e (y1 - y2)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjr : j ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hjr
        rw [horth k, mul_zero]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hjr, zero_mul]
    rw [form_sum, hzero] at hpos
    exact lt_irrefl 0 hpos
  have hd : y1 - y2 = 0 := by
    apply Finsupp.mapDomain_injective he
    rw [hz, Finsupp.mapDomain_zero]
  exact sub_eq_zero.mp hd

theorem iota_range {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (J0 : Finset B) (e : B' → B) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) (p : W) :
    p ∈ parabolic cs (↑J0)ᶜ ↔ ∃ q' : W', ι q' = p := by
  constructor
  · intro hp
    have hle : parabolic cs (↑J0)ᶜ ≤ ι.range := by
      rw [F16.Glue.parabolic_le_iff]
      intro j hj
      rw [Set.mem_compl_iff, Finset.mem_coe] at hj
      obtain ⟨k', rfl⟩ := (hrange j).mp hj
      exact MonoidHom.mem_range.mpr ⟨cs'.simple k', hι k'⟩
    exact MonoidHom.mem_range.mp (hle hp)
  · rintro ⟨q', rfl⟩
    induction q' using CoxeterSystem.simple_induction_left cs' with
    | one =>
      rw [map_one]
      exact Subgroup.one_mem _
    | mul_simple_left q k ih =>
      rw [map_mul, hι]
      have hk : e k ∈ (↑J0 : Set B)ᶜ := by
        rw [Set.mem_compl_iff, Finset.mem_coe]
        exact (hrange (e k)).mpr ⟨k, rfl⟩
      exact Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic cs hk) ih

theorem sigma_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) :
    (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) ∈ cpf cs χ := by
  classical
  rw [F16.CpfApi.mem_cpf_iff]
  refine ⟨J0.image (fun i => -simpleRoot i), ?_, 1, ?_⟩
  · rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
    · intro a ha c hc hac
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      have hij : i ≠ j := fun h => hac (by rw [h])
      rw [F49.C1Api.compat_neg_simple cs χ i _ ((F16.mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩))]
      rw [Finsupp.neg_apply]
      unfold simpleRoot
      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hij), neg_zero]
  · intro v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨-simpleRoot i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [F16.Glue.geometricRepresentation_one_apply]
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rw [F16.Glue.geometricRepresentation_one_apply]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem stab_sigma_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (e : B' → B) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) (u : W) :
    u ∈ stabF cs (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) ↔ ∃ q' : W', u = (if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q' * (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹ := by
  rw [F49.stab_sigmaJ0 cs χ J0 b hJ0, Subgroup.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q', rfl⟩ := (iota_range cs cs' J0 e hrange ι hι p).mp hp
    exact ⟨q', by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩
  · rintro ⟨q', rfl⟩
    exact ⟨ι q', (iota_range cs cs' J0 e hrange ι hι _).mpr ⟨q', rfl⟩,
      by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩

end Exports

end BaseApi

end F58
