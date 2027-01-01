/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorBase.RootSystem.FormB
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step20.Main

@[expose] public section

namespace UCore

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Coxeter

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- **RELABELLED COLOURING**: the colouring `χ` carried to the system `cs.reindex e` (Mathlib). The commutation
field: the simple reflection `i'` of `cs.reindex e` is the simple reflection `e⁻¹ i'` of `cs`
(`CoxeterSystem.reindex_simple`), so equal colours commute by `χ.comm`. -/
def reindexCol {B' : Type} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') :
    Bicolouring (cs.reindex e) where
  colour := fun i' => χ.colour (e.symm i')
  comm := fun i j h => by
    rw [CoxeterSystem.reindex_simple, CoxeterSystem.reindex_simple]
    exact χ.comm (e.symm i) (e.symm j) h

end Coxeter

section Types

/-- **THE NAMES OF THE FINITE IRREDUCIBLE TYPES** (`I2 k` is the dihedral type with `m = k`). -/
inductive TypeName where
  | A (n : ℕ)
  | B (n : ℕ)
  | D (n : ℕ)
  | I2 (k : ℕ)
  | E6
  | E7
  | E8
  | F4
  | H3
  | H4

/-- The rank. -/
def TypeName.rank : TypeName → ℕ
  | .A n => n
  | .B n => n
  | .D n => n
  | .I2 _ => 2
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .H3 => 3
  | .H4 => 4

/-- The range of each name: `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `D_n` (`n ≥ 4`), `I2(k)` (`k ≥ 3`). -/
def TypeName.Valid : TypeName → Prop
  | .A n => 1 ≤ n
  | .B n => 2 ≤ n
  | .D n => 4 ≤ n
  | .I2 k => 3 ≤ k
  | _ => True

def dEntry (n : ℕ) (i j : Fin n) : ℕ :=
  if i = j then 1
  else if (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3
  else 2

/-- `I2(k)` on `Fin 2`. -/
def i2Entry (k : ℕ) (i j : Fin 2) : ℕ :=
  if i = j then 1 else k

def TypeName.entry : (T : TypeName) → Fin T.rank → Fin T.rank → ℕ
  | .A n => fun i j => CoxeterMatrix.A n i j
  | .B n => fun i j => CoxeterMatrix.B n i j
  | .D n => dEntry n
  | .I2 k => i2Entry k
  | .E6 => fun i j => CoxeterMatrix.E₆ i j
  | .E7 => fun i j => CoxeterMatrix.E₇ i j
  | .E8 => fun i j => CoxeterMatrix.E₈ i j
  | .F4 => fun i j => CoxeterMatrix.F₄ i j
  | .H3 => fun i j => CoxeterMatrix.H₃ i j
  | .H4 => fun i j => CoxeterMatrix.H₄ i j

/-- `M` has the entries of the named type `T`. -/
def HasEntries (T : TypeName) (M : CoxeterMatrix (Fin T.rank)) : Prop :=
  ∀ i j : Fin T.rank, M.M i j = T.entry i j

end Types

section Laws

/-- **CLASS (cited, statement).** The classification of the finite irreducible Coxeter systems: after a relabelling
of the index set by `Fin rank`, the matrix has the entries of a named type in its range. -/
def CLASS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (_cs : CoxeterSystem M W), IsIrreducible M →
      ∃ (T : TypeName) (e : B ≃ Fin T.rank), T.Valid ∧ HasEntries T (CoxeterMatrix.reindex e M)

end Laws

end UCore
