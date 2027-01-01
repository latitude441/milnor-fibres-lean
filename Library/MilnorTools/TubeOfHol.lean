/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TubeOfFlat
public import Library.MilnorTools.SimpleApply

@[expose] public section

/-!
# The period statement and the tube statement are equivalent

HAND PROOF. (1) Let `Φ` be the period homeomorphism. Its inverse is flat and one to one. The coordinates of `Φ` in the frame are the basis vectors, so the frame is real at one point for the real form that is pulled back by `Φ` (`real_per`). So the equivalence `REDUCE` gives the tube maps.
(2) The other direction is `REDUCE` for rank at least 2. For rank one the period statement is a direct theorem (`HOLA1`), and the tube statement holds also.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace REDUCEALL

open F1 F16 CLFOLDOPP

def UNIT_REDUCEALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (HolForm cs χ ↔ REDUCE.TubeStar cs χ) ∧ (Fintype.card B = 1 → REDUCE.TubeStar cs χ)

end REDUCEALL

namespace REDUCEALL

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFlat IsRealForm RealAt)

open FANCHAR (Lists)

open Topology Filter

section Real

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the frame of `Φ⁻¹` is real at a point, for the real form of `Φ` -/
theorem real_per (hM : IsIrreducible M) {Φ : Orb cs ≃ₜ CS χ} (hΦ : IsPer cs χ Φ) : RealAt cs χ (CLMAXI.RP Φ) Φ.symm := by
  obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
  obtain ⟨α, e, g, hF⟩ := CLMAXI.frame_ex hM (CLMAXI.flat_of_per hΦ) ⟨z, hz⟩
  refine ⟨_, α, e, g, hF, fun i => ?_⟩
  have hse : Φ (oc cs e) = ⟨z, hz⟩ := by rw [← hF.2.1, Homeomorph.apply_symm_apply]
  refine ⟨α, by rw [hse]; exact hF.1, Pi.single i 1, CLMAXI.ev_reg.1 ?_⟩
  have h1 : Tendsto (fun e' => (Φ (oc cs e'), e')) (𝓝 e) (𝓝 (⟨z, hz⟩, e)) := by
    have := ((Φ.continuous.comp (oc_cont cs)).prodMk continuous_id).tendsto e
    simp only [Function.comp, id] at this
    rwa [hse] at this
  filter_upwards [h1.eventually hF.2.2.2] with e' h2 h
  have h3 : wm χ α (Φ (oc cs ⟨e'.1, h⟩)).1 = g (vc cs e'.1) := h2 (Homeomorph.symm_apply_apply _ _)
  rw [h3, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ i) h)]; simp

theorem tube_of_hol (hM : IsIrreducible M) (h : HolForm cs χ) : REDUCE.TubeStar cs χ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact (REDUCE.unitProof_REDUCE B W M cs hM χ).2.1.2 ⟨CLMAXI.RP Φ, Φ.symm, CLMAXI.real_of_per hM hΦ, CLMAXI.flat_of_per hΦ, Φ.symm.injective, real_per hM hΦ⟩

end Real

theorem unitProof_REDUCEALL : UNIT_REDUCEALL := by
  intro B W _ _ M _ _ cs hM χ
  have h1 : Fintype.card B = 1 → HolForm cs χ := fun h => (HOLA1.unitProof_HOLA1 B W M cs χ).1 h
  refine ⟨⟨tube_of_hol hM, fun h => ?_⟩, fun h => tube_of_hol hM (h1 h)⟩
  have : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  rcases (by omega : Fintype.card B = 1 ∨ 2 ≤ Fintype.card B) with h3 | h3
  · exact h1 h3
  · exact ((REDUCE.unitProof_REDUCE B W M cs hM χ).2.2 h3).2.2 h

end REDUCEALL
