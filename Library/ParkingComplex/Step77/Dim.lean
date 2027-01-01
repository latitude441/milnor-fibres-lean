/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.FaceGlue
public import Library.ParkingComplex.Tool2.Main
public import Library.ParkingComplex.Tool5.Main
public import Library.ParkingComplex.Tool34.Main
public import Library.ParkingComplex.Step71.Main

@[expose] public section

/-!
# An upper bound for the sum of two dimensions

HAND PROOF. Let `K(S, w)` and `K(SR, w)` be the orbit complexes. The theorem says that `(dim K(S, w) + 1) + (dim K(SR, w) + 1) ≤ dim ker(w² - 1)`. The
hypotheses are the bound `ρ ≤ 2 · index + 2` for each frame and the statement that the bounds for the two colours are not both attained. The proof is
the earlier theorem `dim_upper`; this file supplies its other inputs: the list of kinds of orbits, the existence of a frame for each face, the formula
that connects the index of a frame with the number of vertices of the face, the isomorphism of complexes when the colours are exchanged, and the
parity of the dimensions of the fixed spaces.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace DimL

theorem dim_upper_rel {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w) :
    (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ) := by
  exact HXT50.dim_upper cs hirr χ w hGD2 hComp (fun Q F w => HXT34.atom_kind_Kfw Q F w) Glue.frames_t35.1
    Glue.frames_t35.2 (fun χ w hE h1 h2 h3 h4 hsw => HXT5.dim_upper_of_bounds cs hirr χ w hE h1 h2 h3 h4 hsw)
    (fun χ w => HXT5.swap_simpIso cs hirr χ w) (HXT2.finrank_fix_sq cs) (HXT2.eplus_add_eminus_mod_two cs)

end DimL

end F77
