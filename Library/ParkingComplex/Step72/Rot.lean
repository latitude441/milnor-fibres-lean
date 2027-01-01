/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Prim
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# Rules for the rotation and compatibility

HAND PROOF. The file restates facts from earlier files. In the irreducible case the levels divide the almost positive roots. A root `b` is compatible
with `-α_i` exactly when `b_i = 0`; this is the definition with the power `0` of the rotation `R`. The third statement says that `R` sends almost
positive roots to almost positive roots, that compatibility is symmetric, and that `a`, `b` are compatible exactly when `R a`, `R b` are. For the last
part take a power `k` such that `R^(k+1) a` is a negative simple root; by `compat_c1` both relations may be tested with this power, and they are the
same condition on one coordinate.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.Rot

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem levelsL1_of [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    F44.LevelsL1 χ :=
  F44.OptApi.levelsL1_at cs hirr χ

theorem compat_neg_simpleRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    {b : B →₀ ℝ} (hb : b ∈ aPos cs) : Compat χ (-simpleRoot i) b ↔ b i = 0 :=
  (F49.compat_c1 cs χ).2 (-simpleRoot i) ((F44.Bridge.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩)) b hb 0 i rfl

theorem compat_rot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Rphi χ a ∈ aPos cs ∧ ∀ b ∈ aPos cs,
      (Compat χ a b ↔ Compat χ (Rphi χ a) (Rphi χ b)) ∧ (Compat χ a b ↔ Compat χ b a) := by
  intro a ha
  have hRa : Rphi χ a ∈ aPos cs := (F44.Bridge.rphi_bijOn cs χ).mapsTo ha
  refine ⟨hRa, fun b hb => ⟨?_, (F49.compat_c1 cs χ).1 a ha b hb⟩⟩
  constructor
  · intro hab
    obtain ⟨m, j, hm⟩ := (F49.rot_neg cs χ).1 (Rphi χ a) hRa
    have hm' : (Rphi χ)^[m + 1] a = -simpleRoot j := by
      rw [Function.iterate_succ_apply]
      exact hm
    have h := ((F49.compat_c1 cs χ).2 a ha b hb (m + 1) j hm').mp hab
    rw [Function.iterate_succ_apply] at h
    exact ⟨m, j, hm, h⟩
  · rintro ⟨k, i, hk, hki⟩
    refine ⟨k + 1, i, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hk
    · rw [Function.iterate_succ_apply]
      exact hki

end F72.Rot
