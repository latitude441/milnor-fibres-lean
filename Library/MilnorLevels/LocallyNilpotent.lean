/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/LinearAlgebra/End/LocallyNilpotent.lean). -/

instance p1lvOneEnd_LocNil {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsOneApplyEqSelf (Module.End R M) := ⟨fun _ => rfl⟩

public section

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
