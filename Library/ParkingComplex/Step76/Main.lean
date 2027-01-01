/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Library.ParkingComplex.Step76.RayDef
public import Library.ParkingComplex.Step76.XiBase
public import Library.ParkingComplex.Step76.StarFork
public import Library.ParkingComplex.Step76.RealPoint
public import Library.ParkingComplex.Step76.StarOnly
public import Library.ParkingComplex.Step76.StCount
public import Library.ParkingComplex.Step76.FanCertXi
public import Library.ParkingComplex.Step76.Checks

@[expose] public section

/-!
# Facets of the doubled complex, and the reduction to checks: collected statements

HAND PROOF. This file collects three results of the files of this folder; each proof is one reference. Each facet of the doubled complex has `2n`
elements. The maximal faces of the complex are exactly the sets of the rule that defines it. `xi_of_checksAll`: if the list of checks holds for all
irreducible systems, the doubled complex is a complete fan for all of them; the general statements on certificates of fans and the lemma on flags are
hypotheses.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem card_of_mem_xiFacets (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    ∀ c ∈ xiFacets cs χ ω k, c.card = 2 * Fintype.card B := by
  exact F76.XiBase.card_of_mem_xiFacets cs χ ω k

theorem facets_xi (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    facets (Xi cs χ ω k) = xiFacets cs χ ω k := by
  exact F76.XiBase.facets_xi cs χ ω k

end Statements

theorem xi_of_checksAll (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) (hX : XiChecks) : XI := by
  exact F76.Checks.xi_of_checksAll h36u h36c h37 hFlag hX

end F76
