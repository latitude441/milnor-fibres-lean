/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.OrdApi
public import Library.ParkingComplex.Step47.OptApi

@[expose] public section

/-!
# The order of `R`, and diagram automorphisms commute with `R` and `S`

HAND PROOF. `rot_order_gamma`: assume the partition into `h + 2` levels. Then `R^(h+2) = 1` on the
almost positive roots, and if `R^d` fixes one almost positive root, then `h + 2` divides `2d`.
`diag_rx_sx`: a permutation of the simple roots that keeps the matrix and the colours commutes with
`S` and `R` on the vertices of `CPF(W)`. The proofs are in the files `OrdApi` and `OptApi` of this
folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_order_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    (∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) ∧
      ∀ d : ℕ, ∀ a ∈ aPos cs, (Rphi χ)^[d] a = a → (χ.order + 2) ∣ 2 * d := by
  exact OrdApi.rot_order_gamma cs χ hL

theorem diag_rx_sx [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ v ∈ verts (cpf cs χ), dact δ (Sx χ v) = Sx χ (dact δ v)) ∧
      (LevelsL1 χ → ∀ v ∈ verts (cpf cs χ), dact δ (Rx χ v) = Rx χ (dact δ v)) := by
  exact OptApi.diag_rx_sx cs χ δ hδM hδc

end OPT

end F47
