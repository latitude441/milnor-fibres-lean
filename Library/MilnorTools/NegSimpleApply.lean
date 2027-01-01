/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step47.OptApi
public import Library.ParkingComplex.Step48.EdgeAux
public import Library.ParkingComplex.Step48.Levels
public import Library.ParkingComplex.Step48.RootApi

@[expose] public section

/-!
# The cluster complex does not depend on the order of the two colours

HAND PROOF. `swapC` exchanges the two colours of a two-colouring. By `F49.compat_swap`, two almost positive roots are compatible for `χ` exactly when they are compatible for the exchanged colouring. A set of almost positive roots is a face of the cluster complex when its elements are pairwise compatible. So the two complexes have
the same faces (`gamma_swap`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P1C

open F1 F16 FUSS PRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The bicolouring with the two colours exchanged: its black class (colour `true`) is the white class of `χ`. With
`J` = the class of colour `true`, `χ` gives the pair `(J, J') = (black, white)` and `swapC χ` the pair `(white, black)`. -/
def swapC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

end P1C

namespace HXP1CAux

open F1 F16 FUSS PRINTBR HXPRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

section B

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- The cluster complex does not depend on the colouring's order. -/
theorem gamma_swap : gammaC (P1C.swapC χ) = gammaC χ := by
  classical
  unfold gammaC
  apply Finset.filter_congr
  intro f hf
  rw [Finset.mem_powerset] at hf
  constructor
  · intro h a ha b hb hab
    exact (F49.compat_swap cs χ (P1C.swapC χ) (fun i => rfl) a (hf ha) b (hf hb)).1 (h a ha b hb hab)
  · intro h a ha b hb hab
    exact (F49.compat_swap cs χ (P1C.swapC χ) (fun i => rfl) a (hf ha) b (hf hb)).2 (h a ha b hb hab)

end B

end HXP1CAux
