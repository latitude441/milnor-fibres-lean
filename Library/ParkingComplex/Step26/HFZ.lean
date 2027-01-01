/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue

@[expose] public section

/-!
# The compatibility degree on the almost positive roots

HAND PROOF. The degree `D` satisfies `D(-α_i, b) = max(b_i, 0)`, it is symmetric, and it is
invariant under `τ_+` and `τ_-`. The three statements are taken from the file on the compatibility
degree, where they follow from the identity `ε(u, t_e v) = -ε(t_(-e) u, v)`. The proof here
identifies the copies of the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace HFZ

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem hfz_fzDC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ i, ∀ β ∈ aPos cs, fzDC χ (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, fzDC χ a b = fzDC χ b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, fzDC χ (tauC χ e a) (tauC χ e b) = fzDC χ a b) := by
  have hc := Glue.hc χ
  have hD := Glue.fzDC_eq_fzD cs χ
  have hA : ∀ β, β ∈ aPos cs → β ∈ F19.aprRoots cs := fun β h => Glue.mem_aprRoots_of_mem_aPos cs h
  refine ⟨fun i β hβ => ?_, fun a ha b hb => ?_, fun e a ha b hb => ?_⟩
  · rw [hD]
    exact F19.fz_d cs χ.colour hc i β (hA β hβ)
  · rw [hD]
    exact (F19.fz_e cs χ.colour hc a (hA a ha) b (hA b hb)).1
  · rw [hD, Glue.tauC_eq_tau cs χ e]
    exact (F19.fz_e cs χ.colour hc a (hA a ha) b (hA b hb)).2 e

end Exports

end HFZ

end F26
