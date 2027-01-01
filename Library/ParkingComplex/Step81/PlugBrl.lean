/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Tool103.Main
public import Library.ParkingComplex.Tool104.Main
public import Library.ParkingComplex.Tool105.Main
public import Library.ParkingComplex.Tool106.Main
public import Library.ParkingComplex.Tool107.Main
public import Library.ParkingComplex.Tool108.Main

@[expose] public section

/-!
# Facts on the Bruhat order and reduced words

HAND PROOF. The file states six groups of facts in the form that later files take as hypotheses; each proof is one reference to an earlier file. The
product of `h` consecutive blocks of alternating colours is a reduced word of the longest element. An element of a double coset without descents on
the two sides is unique. The product of a subword of a reduced word is below the product of the word in the Bruhat order, defined by chains of
reflections; the converse; and the transitivity. Multiplication by the longest element reverses the order. The map to the smallest element of a coset
keeps the order.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81.PlugBrl

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx103 : HX103 := by
  exact @HXT103.steinbergWord

theorem hx104 : HX104 := by
  exact @HXT104.dcosetMinUnique

theorem hx105 : HX105 := by
  exact @HXT105.subwordToChain

theorem hx106 : HX106 := by
  exact And.intro @HXT106.chainToSubword (And.intro @HXT106.subwordProperty @HXT106.bruhatTrans)

theorem hx107 : HX107 := by
  exact @HXT107.bruhatW0

theorem hx108 : HX108 := by
  exact @HXT108.projMono

end F81.PlugBrl
