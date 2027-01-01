/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step79.Rays
public import Library.ParkingComplex.Step79.SepFun
public import Library.ParkingComplex.Step79.Facets
public import Library.ParkingComplex.Step79.FacetDet
public import Library.ParkingComplex.Step79.Indep
public import Library.ParkingComplex.Step79.SepMinus
public import Library.ParkingComplex.Step79.SepPlus
public import Library.ParkingComplex.Step79.U3Main

@[expose] public section

/-!
# Facets and separation at the walls: collected statements

HAND PROOF. This file collects two results of the files of this folder; each proof is one reference. The facets of the doubled complex are the sheets
of pairs of clusters, moved by group elements. `xiUnfoldedAll_rel`: from the sign statement for pairs of clusters, the change of sign at a flip, the
formula for windows and the formulas for determinants it follows that the rays of each facet are independent and that two facets with a common wall
are on different sides of it.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem mem_facets_xi_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : Finset (XiVtx B)) :
    c ∈ facets (Xi cs χ ω k) ↔ ∃ C C' : Finset (B →₀ ℝ), IsCluster χ C ∧ IsCluster χ C' ∧ ∃ u r : W,
      SheetAdj cs χ ω k C C' r ∧
        c = C.image (fun a => (⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩⟩ : XiVtx B)) ∪
          C'.image (fun b => (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ b)⟩⟩ : XiVtx B)) := by
  exact F79.Facets.mem_facets_xi_iff cs χ ω k c

end U3

theorem xiUnfoldedAll_rel (hORG : OrGAll) (hFZF : FlipSignAll) (hT77 : HX77) (hT79 : HX79) :
    XiUnfoldedAll := by
  exact F79.U3Main.xiUnfoldedAll_rel hORG hFZF hT77 hT79

end F79
