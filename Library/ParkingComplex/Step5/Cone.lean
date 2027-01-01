/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main

@[expose] public section

/-!
# The cone operator and the restriction to a link

HAND PROOF. For a vertex `c`, `capCone c` puts `c` into each simplex, with the sign of the place of `c`, and `capRestr c` takes from a chain the part
on the simplices that contain `c`, and removes `c`. The theorem `coneFacts` collects five facts about these operators and the boundary `∂`: on chains
without `c`, `∂` of  the cone is the chain minus the cone of its boundary; the restriction anticommutes with `∂`; the
two operators respect the degree; and the restriction of a cone gives the chain back. Each is proved coordinate by coordinate, for the simplices with
`c` and those without `c`. The sums over the vertices differ only by signs, and the signs are compared by two identities (`sign_cone`, `sign_restr`),
which come from the rule for the exchange of two vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F5.Cone

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- Internal (suggested): the sign identity behind `cone_bd`. -/
theorem sign_cone (t : Finset V) (c v : V) (hc : c ∈ t) (hv : v ∉ t) :
    sign (insert v t) v * sign (insert v t) c = -(sign t c * sign (insert v (t.erase c)) v) := by
  have hvc : v ≠ c := fun h => hv (h ▸ hc)
  have h := F1.Chain.sign_erase_swap (insert v t) v c (Finset.mem_insert_self v t)
    (Finset.mem_insert_of_mem hc) hvc
  rw [Finset.erase_insert hv, Finset.erase_insert_of_ne hvc] at h
  have hb := F1.Chain.sign_mul_self t c
  have hd := F1.Chain.sign_mul_self (insert v t) c
  linear_combination (sign (insert v t) c * sign t c) * h
    - (sign (insert v t) v * sign (insert v t) c) * hb
    - (sign (insert v (t.erase c)) v * sign t c) * hd

omit [Fintype V] in
/-- Internal (suggested): the sign identity behind `restr_gbd`. -/
theorem sign_restr (t : Finset V) (c v : V) (hc : c ∉ t) (hv : v ∉ t) (hcv : v ≠ c) :
    sign (insert c t) c * sign (insert v (insert c t)) v =
      -(sign (insert v t) v * sign (insert c (insert v t)) c) :=
  F1.Chain.sign_swap t c v hc hv hcv.symm

omit [Fintype V] in
/-- Internal: evaluation of `capCone`. -/
theorem capCone_apply (c : V) (x : Finset V → ℤ) (u : Finset V) :
    capCone c x u = if c ∈ u then sign u c * x (u.erase c) else 0 := rfl

omit [Fintype V] in
/-- Internal: evaluation of `capRestr`. -/
theorem capRestr_apply (c : V) (w : Finset V → ℤ) (t : Finset V) :
    capRestr c w t = if c ∈ t then 0 else sign (insert c t) c * w (insert c t) := rfl

theorem coneFacts : ConeFacts V := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c x hx
    funext t
    by_cases h : c ∈ t
    · rw [Pi.sub_apply, hx t h, zero_sub, capCone_apply c (gbd x) t, ite_eq_left h, F1.Chain.gbd_apply,
        F1.Chain.gbd_apply, Finset.compl_erase,
        Finset.sum_insert (fun hc' => (Finset.mem_compl.1 hc') h),
        Finset.insert_erase h, hx t h, mul_zero, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvt : v ∉ t := Finset.mem_compl.1 hv
      have hvc : v ≠ c := fun e => hvt (e ▸ h)
      rw [capCone_apply, ite_eq_left (Finset.mem_insert_of_mem h), Finset.erase_insert_of_ne hvc]
      have hs := sign_cone t c v h hvt
      linear_combination x (insert v (t.erase c)) * hs
    · rw [Pi.sub_apply, capCone_apply c (gbd x) t, ite_eq_right h, sub_zero, F1.Chain.gbd_apply,
        Finset.sum_eq_single_of_mem c (Finset.mem_compl.2 h)]
      · rw [capCone_apply, ite_eq_left (Finset.mem_insert_self c t), Finset.erase_insert h, ← mul_assoc,
          F1.Chain.sign_mul_self, one_mul]
      · intro v _ hvc
        have hcv : c ∉ insert v t := by
          rw [Finset.mem_insert, not_or]
          exact ⟨Ne.symm hvc, h⟩
        rw [capCone_apply, ite_eq_right hcv, mul_zero]
  ·
    intro c w
    funext t
    by_cases h : c ∈ t
    · rw [capRestr_apply, ite_eq_left h, Pi.neg_apply, F1.Chain.gbd_apply, Finset.sum_eq_zero, neg_zero]
      intro v _
      rw [capRestr_apply, ite_eq_left (Finset.mem_insert_of_mem h), mul_zero]
    · rw [capRestr_apply, ite_eq_right h, Pi.neg_apply, F1.Chain.gbd_apply, F1.Chain.gbd_apply,
        Finset.compl_insert, ← Finset.add_sum_erase _ _ (Finset.mem_compl.2 h)]
      rw [capRestr_apply, ite_eq_left (Finset.mem_insert_self c t), mul_zero, zero_add,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvc : v ≠ c := Finset.ne_of_mem_erase hv
      have hvt : v ∉ t := Finset.mem_compl.1 (Finset.mem_of_mem_erase hv)
      have hcv : c ∉ insert v t := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hvc.symm, h⟩
      rw [capRestr_apply, ite_eq_right hcv, Finset.insert_comm c v t]
      have hs := sign_restr t c v h hvt hvc
      rw [Finset.insert_comm c v t] at hs
      linear_combination w (insert v (insert c t)) * hs
  ·
    intro c n x hx
    rw [F1.Bridge.mem_gradeC_iff] at hx ⊢
    intro u hu
    rw [capCone_apply]
    split_ifs with h
    · have h1 := Finset.card_erase_add_one h
      rw [hx (u.erase c) (by omega), mul_zero]
    · rfl
  ·
    intro c n w hw
    rw [F1.Bridge.mem_gradeC_iff] at hw ⊢
    intro t ht
    rw [capRestr_apply]
    split_ifs with h
    · rfl
    · have h1 := Finset.card_insert_of_notMem h
      rw [hw (insert c t) (by omega), mul_zero]
  ·
    intro c x hx
    funext t
    rw [capRestr_apply]
    split_ifs with h
    · exact (hx t h).symm
    · rw [capCone_apply, ite_eq_left (Finset.mem_insert_self c t), Finset.erase_insert h, ← mul_assoc,
        F1.Chain.sign_mul_self, one_mul]

end F5.Cone
