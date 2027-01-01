/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Basic
public import Library.ParkingComplex.Step44.Orth
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.Top
public import Library.ParkingComplex.Step44.SLift
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.CpfAut
public import Library.ParkingComplex.Step44.JvS
public import Library.ParkingComplex.Step44.JvSR

@[expose] public section

/-!
# The two reflections act on `CPF(W)`

HAND PROOF. The file collects the statements of this folder: the products of `x_a` with the roots of
`c_w` (`form_xv`); the formulas `S(a, y) = (S a, ± y)`, `R(a, y) = (R a, ± y)` and `S R(a, y) = (S R
a, ± y)` with their signs (`sx_eq`, `rx_eq`); the two last levels are the white simple roots and the
negatives of the black simple roots (`top_levels`). `jvtgt_of`: for each finite irreducible Coxeter
group with a bicolouring, `S` and `S R` are automorphisms of the complex `CPF(W)` that commute with
`W`, and each of them is an involution. This statement has the partition of the almost positive
roots into levels as a hypothesis.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem form_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    (∀ i, χ.colour i = false →
        F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ a) = a i / 2) ∧
      ∀ i, χ.colour i = true →
        F16.CoxeterMatrix.geometricForm M
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i)) (xv χ a) = a i / 2 := by
  exact Orth.orth cs χ a

open Classical in
theorem sx_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ v ∈ verts (cpf cs χ),
      Sx χ v = ⟨Sphi χ v.root, if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  exact SLift.slift cs χ

theorem top_levels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i} := by
  exact Top.top cs χ hL

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem rx_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    ∀ v ∈ verts (cpf cs χ),
      Rx χ v = ⟨Rphi χ v.root,
          if (∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨
              ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then -v.pt else v.pt⟩ ∧
        SRx χ v = ⟨Sphi χ (Rphi χ v.root),
          if ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  exact RLift.rlift cs χ hL

theorem jvtgt_of (hL1 : L1) : JVTGT := by
  intro Wc F
  cases F
  · exact JvS.jvS_amb Wc.cs Wc.irr Wc.chi
  · exact JvSR.jvSR_amb Wc.cs Wc.irr Wc.chi (hL1 Wc)

end CORE2

end F44
