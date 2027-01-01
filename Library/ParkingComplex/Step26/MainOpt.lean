/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step26.Opt

@[expose] public section

/-!
# The number of the roots is `n h`

HAND PROOF. For a finite irreducible Coxeter group with `n` simple reflections and the Coxeter
number `h`, the order of `c_b c_w`, the root system has `n h` roots. The proof counts the letters of
the two alternating words for the longest element; see the file `Opt` of this folder.

FIDELITY. This is a support file. It states no numbered result of the paper. The equality is a
classical fact, and it is proved here without a case-by-case check. `h` is defined as the order of
the product of the two colour classes.
-/

namespace F26

attribute [local instance high] Finset.decidableDforallFinset

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem coxnum [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (roots cs).ncard = Fintype.card B * χ.order := by
  exact Opt.coxnum cs hirr χ (hred cs hirr χ)

end OPT

end F26
