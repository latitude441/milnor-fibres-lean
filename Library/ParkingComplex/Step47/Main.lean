/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared
public import Library.ParkingComplex.Step47.DiagApi
public import Library.ParkingComplex.Step47.CpfDiagApi
public import Library.ParkingComplex.Step47.BlkApi
public import Library.ParkingComplex.Step47.ResApi
public import Library.ParkingComplex.Step47.HalfApi

@[expose] public section

/-!
# Levels and diagram automorphisms

HAND PROOF. `blocks_lev`: with the levels `Π_0, …, Π_(h+1)`, `c_b Π_i = Π_(h+2-i)` for `1 ≤ i ≤ h +
1`, `c_w Π_i = Π_(h-i)` for `i ≤ h`, and `S Π_i = Π_(-i)` with the index modulo `h + 2`. `diag_cpf`:
a permutation of the simple roots that keeps the matrix and the colours gives an automorphism of the
complex `CPF(W)` that is compatible with the action of `W`. The proofs are in the files `BlkApi` and
`CpfDiagApi` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem blocks_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    (∀ i, 1 ≤ i → i ≤ χ.order + 1 →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)) '' lev χ i = lev χ (χ.order + 2 - i)) ∧
      (∀ i, i ≤ χ.order →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) '' lev χ i = lev χ (χ.order - i)) ∧
      ∀ i, i ≤ χ.order + 1 → Sphi χ '' lev χ i = lev χ ((χ.order + 2 - i) % (χ.order + 2)) := by
  exact BlkApi.blocks_lev cs χ hL

theorem diag_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ a, Finsupp.mapDomain δ (xv χ a) = xv χ (Finsupp.mapDomain δ a)) ∧
      IsSimpAut (cpf cs χ) (dact δ) ∧
      ∀ φ : W →* W, (∀ i, φ (cs.simple i) = cs.simple (δ i)) →
        ∀ (u : W) (v : CPFVtx B), dact δ (act cs u v) = act cs (φ u) (dact δ v) := by
  exact CpfDiagApi.diag_cpf cs χ δ hδM hδc

end CORE1

end F47
