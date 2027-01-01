/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.RlApi

@[expose] public section

/-!
# The reflection length of the bipartite Coxeter element

HAND PROOF. The Coxeter element `c` has no fixed vector different from `0` in the geometric representation, so Carter's formula `ℓ_T(c) + dim F(c) =
n` gives `ℓ_T(c) = n` (`reflLength_cox`). For a reflection `t`, `ℓ_T(tc) = ℓ_T(c) ± 1`, and no element has a length above `n`; so `ℓ_T(tc) = n - 1`
(`reflLength_reflection_mul_cox`). This says that `t ≤_T c`. So each reflection lies below `c` (`ncc`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Ncc

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem reflLength_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    reflLength cs (χ.prod true * χ.prod false) = Fintype.card B := by
  have h := RlApi.reflLength_add_finrank_ker cs (χ.prod true * χ.prod false)
  have hker : LinearMap.ker
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) - LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact F16.Glue.lemma0_fix cs χ v hv
  rw [hker, finrank_bot] at h
  omega

theorem reflLength_reflection_mul_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {t : W} (ht : cs.IsReflection t) :
    reflLength cs (t * (χ.prod true * χ.prod false)) + 1 = Fintype.card B := by
  have h1 := RlApi.reflLength_reflection_mul cs ht (χ.prod true * χ.prod false)
  have h2 := RlApi.reflLength_le_card cs (t * (χ.prod true * χ.prod false))
  have h3 := reflLength_cox cs χ
  omega

theorem ncc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    reflLength cs (χ.prod true * χ.prod false) = Fintype.card B ∧
      ∀ t : W, cs.IsReflection t → absLe cs t (χ.prod true * χ.prod false) := by
  refine ⟨reflLength_cox cs χ, fun t ht => ?_⟩
  rw [RlApi.absLe_reflection_iff cs ht, reflLength_reflection_mul_cox cs χ ht, reflLength_cox cs χ]

end F48.Ncc
