/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The vector `x_a` for a root of a smaller system

HAND PROOF. Let `e` be the inclusion of the nodes outside `J_0`. (1) `xv_decomp`: the difference `x_(e_* v') - e_* x_(v')` is orthogonal to each
simple root `α_(e k)`. The products `B(α_k, x_a)` are known: for `k` white the value is `a_k / 2`; for `k` black it is `a_k / 2` plus the sum of
`B(α_l, α_k) a_l` over the white nodes `l`. For `a = e_* v'` the coordinates outside the image of `e` are `0`, so the sum over the white nodes is the
sum for the smaller system (`white_sum_restrict`), and the two values agree. (2) `xv_white_perp`: if all nodes of `J_0` are white, then `B(α_i, x_(e_*
v')) = (e_* v')_i / 2 = 0` for `i ∈ J_0`. So the product of the reflections of `J_0` fixes `x_(e_* v')`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace XjApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_{e k}` of `W` is the image `e_*(α'_k)` of the simple root of `W'`. -/
theorem simpleRoot_mapDomain {B' : Type} (e : B' → B) (k : B') :
    (simpleRoot (e k) : B →₀ ℝ) = Finsupp.mapDomain e (simpleRoot k) := by
  unfold simpleRoot
  rw [Finsupp.mapDomain_single]

/-- The white sum of `BaseApi.form_xv_black` restricts along `e`: the terms with `l ∉ range e` vanish
(`(e_* v')_l = 0`), the others reindex by `e` (`B(α_{e l'}, α_{e k}) = B'(α_{l'}, α_k)`). -/
theorem white_sum_restrict [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (v' : B' →₀ ℝ) (k : B') :
    ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = false),
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot (e k)) * (Finsupp.mapDomain e v') l =
      ∑ l ∈ Finset.univ.filter (fun l => χ'.colour l = false),
        F16.CoxeterMatrix.geometricForm M' (simpleRoot l) (simpleRoot k) * v' l := by
  have hsub : (Finset.univ.filter (fun l => χ'.colour l = false)).map ⟨e, he⟩ ⊆
      Finset.univ.filter (fun l => χ.colour l = false) := by
    intro l hl
    rw [Finset.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    rw [Finset.mem_filter] at hl' ⊢
    exact ⟨Finset.mem_univ _, by
      show χ.colour (e l') = false
      rw [← hc l']; exact hl'.2⟩
  have h1 : ∑ l ∈ (Finset.univ.filter (fun l => χ'.colour l = false)).map ⟨e, he⟩,
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot (e k)) * (Finsupp.mapDomain e v') l =
      ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = false),
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot (e k)) * (Finsupp.mapDomain e v') l := by
    refine Finset.sum_subset hsub (fun l hl1 hl2 => ?_)
    have hnr : l ∉ Set.range e := by
      rintro ⟨l', rfl⟩
      refine hl2 (Finset.mem_map.2 ⟨l', ?_, rfl⟩)
      rw [Finset.mem_filter] at hl1 ⊢
      exact ⟨Finset.mem_univ _, by rw [hc l']; exact hl1.2⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnr, mul_zero]
  rw [← h1, Finset.sum_map]
  refine Finset.sum_congr rfl (fun l' _ => ?_)
  simp only [Function.Embedding.coeFn_mk]
  rw [Finsupp.mapDomain_apply_of_injective he, simpleRoot_mapDomain e k, F49.BaseApi.form_mapDomain e hM l' (simpleRoot k)]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_decomp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (v' : B' →₀ ℝ) (k : B') :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v')) = 0 := by
  rw [map_sub, F49.BaseApi.form_mapDomain e hM k (xv χ' v'), sub_eq_zero]
  cases hk : χ'.colour k with
  | false =>
    have hk2 : χ.colour (e k) = false := by rw [← hc k]; exact hk
    rw [(F44.form_xv cs χ (Finsupp.mapDomain e v')).1 (e k) hk2, (F44.form_xv cs' χ' v').1 k hk,
      Finsupp.mapDomain_apply_of_injective he]
  | true =>
    have hk2 : χ.colour (e k) = true := by rw [← hc k]; exact hk
    rw [BaseApi.form_xv_black cs χ (Finsupp.mapDomain e v') (e k) hk2, BaseApi.form_xv_black cs' χ' v' k hk,
      Finsupp.mapDomain_apply_of_injective he]
    congr 1
    exact white_sum_restrict cs χ cs' χ' e he hM hc v' k

theorem xv_white_perp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B)
    (hJ0 : ∀ i ∈ J0, χ.colour i = false) {B' : Type} (e : B' → B) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (v' : B' →₀ ℝ) :
    (∀ i ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e v')) = 0) ∧
      F16.CoxeterSystem.geometricRepresentation cs (J0.toList.map cs.simple).prod (xv χ (Finsupp.mapDomain e v')) =
        xv χ (Finsupp.mapDomain e v') := by
  have h1 : ∀ i ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e v')) = 0 := by
    intro i hi
    have hnr : i ∉ Set.range e := by
      rintro ⟨k', hk'⟩
      exact ((hrange i).2 ⟨k', hk'⟩) hi
    rw [(F44.form_xv cs χ (Finsupp.mapDomain e v')).1 i (hJ0 i hi), Finsupp.mapDomain_of_notMem_range _ _ hnr]
    simp
  refine ⟨h1, ?_⟩
  have h2 : ∑ i ∈ J0, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e v'))) •
      (simpleRoot i : B →₀ ℝ) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [h1 i hi]; simp)
  rw [BaseApi.zJ0_apply cs χ J0 false hJ0, h2, sub_zero]

end Exports

end XjApi

end F58
