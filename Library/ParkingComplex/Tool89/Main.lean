/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# Inversion keeps the Bruhat order, and the stabilizer of a fundamental weight

HAND PROOF. (1) `bruhatInv`: here `x ≤ y` means that a reduced word of `y` has a subword with the
product `x`. Reverse both words: the reversed word is a reduced word of `y⁻¹`, and the reversed
subword has the product `x⁻¹`.

(2) `stabOmega_of_fundamental`: the fundamental weight `ω_t` has the product `1` with `α_t` and `0`
with the other simple roots. So it is in the closed chamber, and it is on exactly the walls of the
generators other than `t`. The stabilizer of a point of the closed chamber is the parabolic subgroup
of its walls (`fix_iff_mem_parabolic`). So `w ω_t = ω_t` exactly if `w` is in the subgroup of the
generators other than `t`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT89

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

section Proved

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem bruhatInv (cs : CoxeterSystem M W) : BruhatInv cs := by
  rintro x y ⟨ws, ws', hr, hy, hs, hx⟩
  refine ⟨ws.reverse, ws'.reverse, (cs.isReduced_reverse_iff ws).mpr hr, ?_, hs.reverse, ?_⟩
  · rw [cs.wordProd_reverse, hy]
  · rw [cs.wordProd_reverse, hx]

theorem stabOmega_of_fundamental [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) : StabOmega cs ω := by
  intro t w
  have hx : ω t ∈ F8.closedChamber M := by
    intro i
    show 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (ω t)
    rw [hω t i]
    split_ifs <;> norm_num
  have hJ : F8.wallIndices M (ω t) = ({t}ᶜ : Set B) := by
    ext i
    show CoxeterMatrix.geometricForm M (simpleRoot i) (ω t) = 0 ↔ i ∈ ({t}ᶜ : Set B)
    rw [hω t i, Set.mem_compl_iff, Set.mem_singleton_iff]
    split_ifs with h <;> simp [h]
  have key := F8.fix_iff_mem_parabolic cs hx w
  rw [hJ] at key
  exact key

end Proved

end HXT89
