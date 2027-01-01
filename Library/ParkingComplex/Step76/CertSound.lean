/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Library.ParkingComplex.Tool13.Main

@[expose] public section

/-!
# The certificate for a complete fan is sufficient

HAND PROOF. A certificate for a fan consists of: a complex whose facets are independent sets of rays with as many elements as the dimension; for each
facet and each of its vertices exactly one other facet that contains the remaining vertices, on the other side of the common wall; and one general
point that lies in exactly one cone. The theorem says that such a family is a complete fan. It takes three statements as hypotheses: a general point
lies in exactly one maximal cone, each point lies in some maximal cone, and the last assembly of the definition from these two and a fact on cones.
The fact is that cones meet in the cone of the common face if each vector has only one expression by a face; it is an earlier theorem and is supplied
here.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.CertSound

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `FanCertSound` from the two halves on the cones of a certificate, `isCompleteFan_of_fanCert` (named hypotheses)
and `coneOf_inter_of_global_unique`. -/
theorem fanCertSound_core (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert) :
    FanCertSound := by
  intro U _ _ ι _ E _ ρ Φ h
  exact h37 U ι E ρ Φ h (h36u U ι E ρ Φ h) (h36c U ι E ρ Φ h)
    (fun hGU => HXT13.coneOf_inter_of_global_unique hGU)

end F76.CertSound
