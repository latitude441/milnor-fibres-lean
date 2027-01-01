/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.XiBase
public import Library.ParkingComplex.Step76.StCount

@[expose] public section

/-!
# The certificate for the doubled complex

HAND PROOF. The theorem builds the certificate for a complete fan (see the definition `FanCert`) for the doubled complex in `V × V` from the checks
that are hypotheses. The facets are the sets of the rule and each has `2n` elements, and `V × V` has the dimension `2n`. A facet exists, because the
general point lies in one, so the family is a complex. Independence and the separation at a wall are the hypothesis `XiUnfolded`; the condition that
each wall lies in exactly one other facet is `XiClosed`. The general point that lies in exactly one cone comes from `xi_st_point`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.FanCertXi

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_fanCert (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC0 : XiClosed cs χ ω k) (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k)
    (hST : XiRealStar cs χ ω k) (hRP : XiRealPairs cs χ ω k) :
    Nonempty (FanCert (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k)) := by
  obtain ⟨p, hgen, hcov⟩ := F76.StCount.xi_st_point hFlag cs χ ω hω k hC1 hC3 hST hRP
  have hne : (xiFacets cs χ ω k).Nonempty := by
    obtain ⟨_, _, _, _, -, -, -, hfac, -⟩ := hST
    exact ⟨_, hfac fun _ => true⟩
  refine ⟨⟨F76.XiBase.xi_isComplex cs χ ω k hne, ?_, hC1.1, fun _ _ _ _ => Submodule.mem_top, hC0, hC1.2, p,
    Submodule.mem_top, hgen, hcov⟩⟩
  intro c hc
  rw [F76.XiBase.facets_xi] at hc
  rw [F76.XiBase.card_of_mem_xiFacets cs χ ω k c hc, F76.XiBase.finrank_top_prod]

end Statements

end F76.FanCertXi
