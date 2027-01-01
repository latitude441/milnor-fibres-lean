/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Bridge
public import Library.ParkingComplex.Step77.FaceGlue
public import Library.ParkingComplex.Step77.Dim
public import Library.ParkingComplex.Step77.BridgeQ3
public import Library.ParkingComplex.Step77.Trace
public import Library.ParkingComplex.Step77.Opp
public import Library.ParkingComplex.Step77.Gd2
public import Library.ParkingComplex.Step77.Comp

@[expose] public section

/-!
# Frames of faces and the bound for the dimensions: collected statements

HAND PROOF. This file collects results of the files of this folder; each proof is one reference. The basic properties of frames of a face; the bound
`ρ ≤ 2 · index + 2` for each frame (`gd2_all`); the statement that the bounds for the two colours are not both attained (`frame_comp`); from these two
the bound `(dim K(S, w) + 1) + (dim K(SR, w) + 1) ≤ dim ker(w² - 1)` (`dim_upper_rel`); and the statements on linear maps, components and conjugation
that are used as hypotheses.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

theorem t53_comp_vanish_A : T53_comp_vanish_A := by
  exact Br.t53_comp_vanish_A

theorem frames_t40 (Q : CoxFactor) (w : Q.G) :
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H) ∧
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x) ∧
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x) ∧
    (∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))) := by
  exact Glue.frames_t40 Q w

theorem dim_upper_rel {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w) :
    (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ) := by
  exact DimL.dim_upper_rel cs hirr χ w hGD2 hComp

end CORE1

section CORE2

theorem gd2_all (h52top : T52_nonreal_top_le) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (Q : CoxFactor) (w : Q.G) : FrameGD2 Q w := by
  exact G2.gd2_all h52top h52bound hmulti Q w

theorem frame_comp (h55sat : T55_sat_component) (h55int : T55_intrinsic_comp) (h56fix : T56_fix_conj)
    (h56comp : T56_conj_component) (h56conj : T56_frame_conj) (h56zero : T56_exact_zero)
    (h52top : T52_nonreal_top_le) (h52sum : T52_orbit_sum) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (hR1 : R1Tripod) (hR2 : R2Inner) (hR3 : R3Bipart) (Q : CoxFactor) (w : Q.G) : FrameComp Q w := by
  exact Cp.frame_comp h55sat h55int h56fix h56comp h56conj h56zero h52top h52sum h52bound hmulti
    hR1 hR2 hR3 Q w

end CORE2

section Q3

theorem t52_nonreal_top_le : T52_nonreal_top_le := by
  exact Q3.t52_nonreal_top_le

theorem t52_orbit_sum : T52_orbit_sum := by
  exact Q3.t52_orbit_sum

theorem t52_orbit_bound : T52_orbit_bound := by
  exact Q3.t52_orbit_bound

theorem t55_intrinsic_comp : T55_intrinsic_comp := by
  exact Q3.t55_intrinsic_comp

theorem t55_sat_component : T55_sat_component := by
  exact Q3.t55_sat_component

theorem t56_fix_conj : T56_fix_conj := by
  exact Q3.t56_fix_conj

theorem t56_conj_component : T56_conj_component := by
  exact Q3.t56_conj_component

theorem t56_frame_conj : T56_frame_conj := by
  exact Q3.t56_frame_conj

theorem t56_exact_zero : T56_exact_zero := by
  exact Q3.t56_exact_zero

end Q3

end F77
