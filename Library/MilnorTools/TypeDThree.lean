/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InnerDvLast

@[expose] public section

/-!
# Positivity for `D_6` and `H_3` at odd `m`

HAND PROOF. `posoddS_D6` is the theorem for `D_n` (`dnpos`) at `n = 6`. `posoddS_H3` follows from it by the reduction theorem `REDS.thm_REDS`, which goes from `D_6` to `H_3`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open THMRED

namespace DNPOS

instance : Fact (4 ≤ 6) := ⟨by norm_num⟩

/-- `POSODDS` for `D_6`, in the form of the hypothesis of Theorem RED. -/
theorem posoddS_D6 (m : ℕ) (hm : Odd m) : REDS.POSODDS.{0} gramD6 m := dnpos 6 m hm

/-- **The join with Theorem RED**: `POSODDS` for `H_3`, every odd `m`, with no hypothesis. -/
theorem posoddS_H3.{v} (m : ℕ) (hm : Odd m) : REDS.POSODDS.{v} (gramOf CoxeterMatrix.H₃) m := (REDS.thm_REDS.{v} m hm).2.1 (posoddS_D6 m hm)

end DNPOS
