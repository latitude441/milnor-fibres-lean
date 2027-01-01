/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.StarFork
public import Library.ParkingComplex.Step76.FanCertXi
public import Library.ParkingComplex.Step76.CertSound

@[expose] public section

/-!
# The doubled complex is a complete fan if the checks hold

HAND PROOF. The theorems reduce the statement that the doubled complex is a complete fan to a list of checks: each wall lies in exactly two facets,
the rays of a facet are independent and neighbour facets are on different sides of the wall, a condition on the vertices with an angle that is not a
multiple of `π`, the description of the star of a real chamber, and a condition on pairs of real rays. By `xi_fanCert` these checks give a certificate
for a fan, and by `fanCertSound_core` a certificate gives a complete fan. The second theorem states this for all irreducible systems at the same time
and derives the condition on the star from its two parts. The general statements on certificates and the lemma on flags of the Coxeter complex are
hypotheses here.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.Checks

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_of_checks (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC0 : XiClosed cs χ ω k) (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k)
    (hST : XiRealStar cs χ ω k) (hRP : XiRealPairs cs χ ω k) :
    XIAt cs χ ω k := by
  obtain ⟨h⟩ := F76.FanCertXi.xi_fanCert hFlag cs χ ω hω k hC0 hC1 hC3 hST hRP
  exact F76.CertSound.fanCertSound_core h36u h36c h37 _ _ _ _ _ h

end Statements

theorem xi_of_checksAll (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) (hX : XiChecks) : XI := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  obtain ⟨h0, h1, h3, hS, hR, hrp⟩ := hX B W M cs hM χ ω hω k hk
  exact xi_of_checks h36u h36c h37 hFlag cs χ ω hω k h0 h1 h3
    (F76.StarFork.xiRealStar_of_star cs χ ω k hS hR) hrp

end F76.Checks
