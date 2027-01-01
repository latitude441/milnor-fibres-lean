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
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step10.PureConn

@[expose] public section

namespace L40ADM

/-- A coordinate value of `W_O = W_N`: `z` is `0`, `s σ` the sign `σ` (`true` = `+`), `T` the top. -/
inductive WO where
  | z
  | s (sgn : Bool)
  | T
  deriving DecidableEq, Fintype

/-- A coordinate value of `W_E`: `bot`, `h ±`, the item `i(o, h)`, `o ±`, `top` (`true` = `+`). -/
inductive WE where
  | bot
  | h (sgn : Bool)
  | i (ori hlf : Bool)
  | o (sgn : Bool)
  | top
  deriving DecidableEq, Fintype

/-- An element of `W_O^a × W_N^b × W_E^c`: PO, NO and PE coordinates. -/
inductive El (a b c : ℕ) where
  | mk (po : Fin a → WO) (no : Fin b → WO) (pe : Fin c → WE)
  deriving DecidableEq, Fintype

noncomputable instance (a b c : ℕ) : LinearOrder (El a b c) :=
  LinearOrder.lift' (Fintype.equivFin (El a b c)) (Fintype.equivFin (El a b c)).injective

variable {a b c : ℕ}

/-- F-label: PO a signed set of size `≡ pA (mod 2)`, NO all `0`, PE in `{bot, o±}`, not both parts empty. -/
def isF (pA : ℕ) : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, p k ≠ .T) && decide ((Finset.univ.filter (fun k => p k ≠ .z)).card % 2 = pA) &&
        decide (∀ k, n k = .z) && decide (∀ u, e u = .bot ∨ ∃ σ, e u = .o σ) &&
          !(decide (∀ k, p k = .z) && decide (∀ u, e u = .bot))

/-- D-element: PO all `±`, NO all `±`, PE in `{h±, o±}`. -/
def isD : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, ∃ σ, p k = .s σ) && decide (∀ k, ∃ σ, n k = .s σ) &&
        decide (∀ u, ∃ σ, e u = .h σ ∨ e u = .o σ)

/-- T-label: PO all `T`, NO in `{±, T}` with non-`T` part of size `≡ pB (mod 2)`, PE in `{h±, top}`, not both
parts empty. -/
def isT (pB : ℕ) : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, p k = .T) && decide (∀ k, n k ≠ .z) &&
        decide ((Finset.univ.filter (fun k => n k ≠ .T)).card % 2 = pB) &&
          decide (∀ u, e u = .top ∨ ∃ σ, e u = .h σ) &&
            !(decide (∀ k, n k = .T) && decide (∀ u, e u = .top))

end L40ADM

namespace CMADMAux

open L40ADM

variable {a b c pA pB : ℕ} {κ : Bool}

noncomputable def enumOrder (V : Type) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

namespace Residual

inductive Core (pA pB : ℕ) : Option (El a b c) → Option (El a b c) → Prop
  | whole : Core pA pB none none
  | belowF (x) (hf : isF pA x = true) : Core pA pB none (some x)
  | belowD (x) (hd : isD x = true) : Core pA pB none (some x)
  | aboveT (x) (ht : isT pB x = true) : Core pA pB (some x) none
  | aboveD (x) (hd : isD x = true) : Core pA pB (some x) none

end Residual

end CMADMAux
