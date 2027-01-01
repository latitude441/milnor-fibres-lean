/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.MilnorBase.RootSystem.FormB
public import Mathlib.Tactic
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step16.CpfApi
public import Library.MilnorTools.TransCond

@[expose] public section

namespace DNM9

open DNM1 DNM4A DNM5

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

@[instance_reducible]
noncomputable def AtomC.linearOrder (n : ℕ) : LinearOrder (AtomC n) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] AtomC.linearOrder

def dM (n : ℕ) (i j : Fin n) : ℕ :=
  if i = j then 1
  else if (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3
  else 2

/-- The Coxeter matrix `M` on `Fin n` is of type `D_n`: its entries are `dM n i j`. -/
def IsTypeD (n : ℕ) (M : CoxeterMatrix (Fin n)) : Prop :=
  ∀ i j : Fin n, M.M i j = dM n i j

end DNM9
