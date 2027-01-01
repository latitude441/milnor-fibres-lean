/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Step77.Main
public import Library.ParkingComplex.Tool100.Main

@[expose] public section

/-!
# The second component has a branch root

HAND PROOF. The theorem gives, for one copy of the structure "frame of a face", the following result of another file: if the bound for the first frame
is attained at a component `C_0`, and `x` conjugates the elements of the two frames, then `x C_0` lies in a component of the second frame that the
second frame keeps and that has a canonical simple root with three neighbours. The inputs are supplied: the fixed space and the components of a
conjugate, and the facts that `t` keeps `H` and that `g²` fixes `H`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81.R1In

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem r1Tripod_in : F77.R1Tripod := by
  have h56fix : HXT100.T56_fix_conj := by
    intro B W _ M cs x y
    exact F77.t56_fix_conj cs x y
  have h56comp : HXT100.T56_conj_component := by
    intro B W _ M _ _ _ cs x U C hC
    exact F77.t56_conj_component cs x U C hC
  have hR1 : HXT100.R1Tripod := HXT100.r1Tripod h56fix h56comp
    (fun Q w s hs fr => (F77.frames_t40 Q w).1 s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩)
    (fun Q w s hs fr => (F77.frames_t40 Q w).2.2.1 s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩)
  intro Q w s hs fr C0 hsat s' hs' fr' x hx
  exact hR1 Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C0 hsat s' hs' ⟨fr'.u, fr'.f, fr'.hf, fr'.hsheet⟩ x hx

end F81.R1In
