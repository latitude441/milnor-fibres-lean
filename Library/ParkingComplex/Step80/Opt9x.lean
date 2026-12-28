/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ParkingComplex.Step80.Opt91
import Library.ParkingComplex.Step80.Opt92
import Library.ParkingComplex.Step80.Opt93
import Library.ParkingComplex.Step80.Opt94
import Library.ParkingComplex.Step80.Opt95
import Library.ParkingComplex.Step80.Opt96
import Library.ParkingComplex.Step80.Opt97

/-!
# The hypotheses on labels and real rays together

HAND PROOF. The theorem joins the seven statements of the files of this folder into one: the four cases on the products of labels, the rotation, the
statement on levels that differ by four, the reduction to the middle range, the flag lemma, the rays of the star of a real chamber, and the pairs of
real rays. The proof is the list of the seven references.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt9x

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx9x : F78.HX91 ∧ F78.HX92 ∧ F78.HX93 ∧ F78.HX94 ∧ F78.HX95 ∧ F78.HX96 ∧ F78.HX97 := by
  exact ⟨F80.Opt91.hx91, F80.Opt92.hx92, F80.Opt93.hx93, F80.Opt94.hx94, F80.Opt95.hx95, F80.Opt96.hx96,
    F80.Opt97.hx97⟩

end F80.Opt9x
