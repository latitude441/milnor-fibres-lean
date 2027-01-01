/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Tool5.Main
public import Library.ParkingComplex.Tool98.Main
public import Library.ParkingComplex.Tool99.Main

@[expose] public section

/-!
# Canonical simple roots and the simple roots in a component

HAND PROOF. The theorem gives the following statement for the frame of a face: let `C` be a component that the frame keeps, and let `J_0` be the nodes
of the colour whose simple roots are in `C` and which are not fixed by the face. Then a canonical simple root in `C` that is not one of the `α_j`, `j
∈ J_0`, has the coordinate `0` at each `j ∈ J_0`. It is a theorem of an earlier file. Here its two inputs are supplied (a theorem on canonical simple
roots, and the statement on the extension of a face by negative simple roots), and the frame is written in the other copy of the same structure.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81.MultiA

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem multiAFace_in : F77.MultiAFace := by
  have hMA : HXT99.MultiAFace := HXT99.multiAFace HXT98.canonVanish (by
    intro B W _ M _ _ _ cs χ f hf J0 hz
    exact HXT5.neg_simple_ext cs χ f hf J0 hz)
  intro Q w s hs fr C hC hkept J0 hJ0 b hb hbC hne j hj
  exact hMA Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C hC hkept J0 hJ0 b hb hbC hne j hj

end F81.MultiA
