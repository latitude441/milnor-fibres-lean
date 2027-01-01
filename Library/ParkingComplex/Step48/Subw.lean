/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.RlApi

@[expose] public section

/-!
# The subword property of the absolute order

HAND PROOF. Let `t_1, ..., t_m` be reflections with product `w` and `ℓ_T(w) = m`, and let `u` be the product of a sublist of `k` of them, in the same
order. The theorem `subword` says that `ℓ_T(u) = k` and `u ≤_T w`. First, by induction on the list, `w = u v`, where `v` is a product of `m - k`
reflections (`exists_hurwitz`): a reflection `a` that is not in the sublist moves to the right through `u`, because `a u = u (u⁻¹ a u)` and `u⁻¹ a u`
is a reflection. Then `m = ℓ_T(w) ≤ ℓ_T(u) + ℓ_T(v) ≤ k + (m - k)`, so both bounds are equalities, and `u⁻¹ w = v` gives `u ≤_T w`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Subw

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem exists_hurwitz (cs : CoxeterSystem M W) {ts us : List W} (hts : ∀ t ∈ ts, cs.IsReflection t)
    (hsub : us.Sublist ts) :
    ∃ vs : List W, us.length + vs.length = ts.length ∧ (∀ v ∈ vs, cs.IsReflection v) ∧
      ts.prod = us.prod * vs.prod := by
  induction hsub with
  | slnil => exact ⟨[], by simp, by simp, by simp⟩
  | @cons l₁ l₂ a hsub ih =>
    have hts' : ∀ t ∈ l₂, cs.IsReflection t := fun t ht => hts t (List.mem_cons_of_mem a ht)
    obtain ⟨vs, hlen, hvs, hprod⟩ := ih hts'
    have ha : cs.IsReflection a := hts a List.mem_cons_self
    refine ⟨(l₁.prod⁻¹ * a * l₁.prod) :: vs, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have h := ha.conj l₁.prod⁻¹
        rwa [inv_inv] at h
      · exact hvs v hv
    · rw [List.prod_cons, List.prod_cons, hprod]
      simp only [mul_assoc, mul_inv_cancel_left]
  | @cons_cons l₁ l₂ a hsub ih =>
    have hts' : ∀ t ∈ l₂, cs.IsReflection t := fun t ht => hts t (List.mem_cons_of_mem a ht)
    obtain ⟨vs, hlen, hvs, hprod⟩ := ih hts'
    refine ⟨vs, ?_, hvs, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [List.prod_cons, List.prod_cons, hprod, mul_assoc]

theorem subword [Finite W] (cs : CoxeterSystem M W) (ts us : List W) (hts : ∀ t ∈ ts, cs.IsReflection t)
    (hred : reflLength cs ts.prod = ts.length) (hsub : us.Sublist ts) :
    reflLength cs us.prod = us.length ∧ absLe cs us.prod ts.prod := by
  obtain ⟨vs, hlen, hvs, hprod⟩ := exists_hurwitz cs hts hsub
  have hus : ∀ u ∈ us, cs.IsReflection u := fun u hu => hts u (hsub.subset hu)
  have h1 := F48.RlApi.reflLength_le_length cs us hus
  have h2 := F48.RlApi.reflLength_le_length cs vs hvs
  have h3 := F48.RlApi.reflLength_mul_le cs us.prod vs.prod
  rw [← hprod] at h3
  have hu : reflLength cs us.prod = us.length := by omega
  have hv : reflLength cs vs.prod = vs.length := by omega
  refine ⟨hu, ?_⟩
  have hq : us.prod⁻¹ * ts.prod = vs.prod := by rw [hprod, inv_mul_cancel_left]
  rw [F48.RlApi.absLe_iff, hq, hu, hv]
  omega

end F48.Subw
