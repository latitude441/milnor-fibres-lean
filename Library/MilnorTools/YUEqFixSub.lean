/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CardNNeZero
public import Library.ParkingComplex.Step61.RankApi

@[expose] public section

/-!
# The dimension of the space `Y_U`

HAND PROOF. Let `S` be the set of the simple reflections of a finite Coxeter group and `U ⊆ S`.
`Y_U` is the set of the vectors that all `s_i`, `i ∉ U`, fix. A vector that the generators of the
parabolic subgroup `W_(S ∖ U)` fix is fixed by the whole subgroup, so `Y_U` is the fixed space of
`W_(S ∖ U)` (`YU_eq_fixSub`). By an earlier theorem the fixed space of a parabolic subgroup `W_J`
has the dimension `|S| - |J|`. So `dim Y_U = |U|`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P2DIMYU

/-- **dim Y_U = |U|.** -/
def DIMYU : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (U : Finset B), Module.finrank ℝ (P2L6C.YU cs U) = U.card

def UNIT_P2DIMYU : Prop := DIMYU

end P2DIMYU

namespace HXP2DIMYUAux

open F16

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- `Y_U` is the fixed space of the standard parabolic subgroup `W_(S - U)` (conjugated by `1`). -/
theorem YU_eq_fixSub (cs : CoxeterSystem M W) (U : Finset B) :
    P2L6C.YU cs U = F61.RankApi.fixSub cs
      ((F16.parabolic cs ((Finset.univ \ U : Finset B) : Set B)).map (MulAut.conj (1 : W)).toMonoidHom) := by
  ext v
  simp only [P2L6C.YU, Submodule.mem_iInf, PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    F61.RankApi.mem_fixSub, sub_eq_zero]
  constructor
  · intro h w hw
    obtain ⟨x, hx, rfl⟩ := hw
    simp only [map_one, MonoidHom.one_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    have key : ∀ y ∈ F16.parabolic cs ((Finset.univ \ U : Finset B) : Set B),
        F16.CoxeterSystem.geometricRepresentation cs y v = v := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hi' : i ∉ U := by simpa using hi
        exact h i hi'
      | one => simp
      | mul y z _ _ ihy ihz => rw [map_mul, Module.End.mul_apply, ihz, ihy]
      | inv y _ ihy =>
        have h1 := congrArg (F16.CoxeterSystem.geometricRepresentation cs y⁻¹) ihy
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
        exact h1.symm
    simpa using key x hx
  · intro h i hi
    have hmem : cs.simple i ∈
        (F16.parabolic cs ((Finset.univ \ U : Finset B) : Set B)).map (MulAut.conj (1 : W)).toMonoidHom := by
      refine ⟨cs.simple i, Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩, ?_⟩
      simp
    exact h _ hmem

end HXP2DIMYUAux

theorem P2DIMYU.unitProof_P2DIMYU : P2DIMYU.UNIT_P2DIMYU := by
  intro B W _ _ _ _ _ M cs U
  rw [HXP2DIMYUAux.YU_eq_fixSub cs U, F61.RankApi.finrank_fixSub_conj_parabolic cs 1 (Finset.univ \ U),
    Finset.card_univ_diff]
  have := Finset.card_le_univ U
  omega
