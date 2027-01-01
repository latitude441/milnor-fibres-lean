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
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorTools.LinearOrder

@[expose] public section

/-!
# Signed permutations as permutations of the points `(j, ±)`

WHAT THE FILE HAS. A signed permutation of `n` letters is a pair of a permutation `π` and a sign function `s`. `encode` sends it to the permutation `(j, b) ↦ (π j, b + s(π j))` of the set of the `2n` points `(j, b)`: first permute the letters (`axis`), then change the signs (`mask`). `neg` is the change of all signs, `(j, b) ↦ (j, 1 - b)`.

HAND PROOF. `mask s` is its own inverse, because `b + s + s = b` for bits. The formulas for the values are the definitions. The formula for `neg` is checked for the two values of the sign.

FIDELITY. This is a support file. It states no printed result.
-/

namespace COXPD

open DNM1 DNM4A DNM9

def neg (n : ℕ) : Equiv.Perm (Fin n × Bool) :=
  Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.swap false true)

end COXPD

namespace COXPDAux

open COXPD DNM9 DNM1 DNM4A

abbrev Pt (n : ℕ) := Fin n × Bool

def axis {n : ℕ} (q : Equiv.Perm (Fin n)) : Equiv.Perm (Pt n) :=
  q.prodCongr (Equiv.refl Bool)

def mask {n : ℕ} (s : Fin n → Bool) : Equiv.Perm (Pt n) where
  toFun p := (p.1, p.2 ^^ s p.1)
  invFun p := (p.1, p.2 ^^ s p.1)
  left_inv := by rintro ⟨j, b⟩; cases b <;> cases h : s j <;> simp [h]
  right_inv := by rintro ⟨j, b⟩; cases b <;> cases h : s j <;> simp [h]

@[simp] theorem mask_apply {n : ℕ} (s : Fin n → Bool) (j : Fin n) (b : Bool) :
    mask s (j, b) = (j, b ^^ s j) := rfl

@[simp] theorem axis_apply {n : ℕ} (q : Equiv.Perm (Fin n)) (j : Fin n) (b : Bool) :
    axis q (j, b) = (q j, b) := rfl

def encode {n : ℕ} (u : SPerm n) : Equiv.Perm (Pt n) := mask u.2 * axis u.1

@[simp] theorem encode_apply {n : ℕ} (u : SPerm n) (j : Fin n) (b : Bool) :
    encode u (j, b) = (u.1 j, b ^^ u.2 (u.1 j)) := rfl

@[simp] theorem neg_apply {n : ℕ} (j : Fin n) (b : Bool) :
    COXPD.neg n (j, b) = (j, !b) := by cases b <;> simp [COXPD.neg]

end COXPDAux
