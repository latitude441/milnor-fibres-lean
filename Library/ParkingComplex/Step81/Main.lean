/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Step81.Core1
public import Library.ParkingComplex.Step81.MultiA
public import Library.ParkingComplex.Step81.R1In
public import Library.ParkingComplex.Step81.R23In

@[expose] public section

/-!
# Clusters as reduced words, and inputs for the frames: collected statements

HAND PROOF. This file collects results of the files of this folder; each proof is one reference. If the positions of a cluster are removed from the
word of all levels, a reduced word of the longest element remains (`clusterIsFacet_all`). The equality of the products of labels in the middle range
(`g2MiddleAll_rel`). Both have hypotheses on words and on the Bruhat order. The last four theorems are the inputs on the components of a frame of a
face: the coordinates of canonical simple roots, the branch root in the second component, the reflections inside a component, and the trace `-2`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section CORE1

theorem clusterIsFacet_all (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    ClusterIsFacetAll := by
  exact F81.Core1.clusterIsFacet_all hT84 hT85 hT86 hT87 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122
      hT123 hT124

theorem g2MiddleAll_rel (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    F78.G2MiddleAll := by
  exact F81.Core1.g2MiddleAll_rel hT84 hT85 hT86 hT87 hT88 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122
      hT123 hT124

end CORE1

section CORE2

theorem multiAFace_in : F77.MultiAFace := by
  exact F81.MultiA.multiAFace_in

theorem r1Tripod_in : F77.R1Tripod := by
  exact F81.R1In.r1Tripod_in

theorem r2Inner_in : F77.R2Inner := by
  exact F81.R23In.r2Inner_in

theorem r3Bipart_in : F77.R3Bipart := by
  exact F81.R23In.r3Bipart_in

end CORE2

end F81
