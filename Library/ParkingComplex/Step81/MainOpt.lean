/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Main
public import Library.ParkingComplex.Step81.PlugBru
public import Library.ParkingComplex.Step81.PlugBrl
public import Library.ParkingComplex.Step81.PlugN1

@[expose] public section

/-!
# The inputs on words and on the Bruhat order: collected statements

HAND PROOF. This file collects the statements that `clusterIsFacet_all` and `g2MiddleAll_rel` take as hypotheses; each proof is one reference to a
file of this folder. They are about the levels as positions of a word, the comparison of products in the Bruhat order, double cosets, the endpoints of
a window, the symmetries of the Bruhat order, reduced words of the longest element, and the exchange of one position in such a word.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section OPT

theorem hx84 : HX84 := by
  exact F81.PlugBru.hx84

theorem hx85 : HX85 := by
  exact F81.PlugBru.hx85

theorem hx86 : HX86 := by
  exact F81.PlugBru.hx86

theorem hx87 : HX87 := by
  exact F81.PlugBru.hx87

theorem hx88 : HX88 := by
  exact F81.PlugBru.hx88

theorem hx89 : HX89 := by
  exact F81.PlugBru.hx89

theorem hx103 : HX103 := by
  exact F81.PlugBrl.hx103

theorem hx104 : HX104 := by
  exact F81.PlugBrl.hx104

theorem hx105 : HX105 := by
  exact F81.PlugBrl.hx105

theorem hx106 : HX106 := by
  exact F81.PlugBrl.hx106

theorem hx107 : HX107 := by
  exact F81.PlugBrl.hx107

theorem hx108 : HX108 := by
  exact F81.PlugBrl.hx108

theorem hx120 : HX120 := by
  exact F81.PlugN1.hx120

theorem hx121 : HX121 := by
  exact F81.PlugN1.hx121

theorem hx122 : HX122 := by
  exact F81.PlugN1.hx122

theorem hx123 : HX123 := by
  exact F81.PlugN1.hx123

theorem hx124 : HX124 := by
  exact F81.PlugN1.hx124

end OPT

end F81
