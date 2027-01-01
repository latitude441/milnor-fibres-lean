/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.ChallengeFaces
public import MilnorFibres.ShortProofs.GraphFaces
public import MilnorFibres.ShortProofs.PlaneCurveHomology

@[expose] public section

/-!
# The two statements of `AuditExtra/ChallengeFaces.lean` from the theorems of the release

The definitions of the two files agree up to the way in which they are written, so each proof is one application.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.AuditSolution

/-- Each face of each connected finite graph in the sphere is an open disc with a closed walk as boundary. -/
theorem faces_of_graphs : ChallengeFaces.Faces_of_graphs := by
  intro E _ _ h2 X v e a b hg hX F hF
  exact PlaneGraph.schoenflies_faces h2 X v e a b
    ⟨hg.vertices_distinct, hg.edges_continuous, hg.inner_points_distinct, hg.inner_points_not_vertices, hg.ends_are_vertices, hg.union⟩ hX F hF

theorem curve_eq (d : ℕ) (P : MvPolynomial (Fin 2) ℂ) : ChallengeFaces.planeCurve d P = GenusOfSurface.planeCurve (RankTwoForm.curve d P) := by
  ext p
  show _ = _ ↔ MvPolynomial.eval p.rep (RankTwoForm.curve d P) = 0
  rw [RankTwoForm.ev_curve, sub_eq_zero]

/-- The first homology of the curve `P(x_0, x_1) = x_2^d` is free of the rank `(d-1)(d-2)`. -/
theorem homology_of_curve : ChallengeFaces.Homology_of_curve := by
  intro k _ _ _ _ d hd P hP hs
  rw [curve_eq]
  exact PlaneCurveHomology.curve_homology (k := k) hd hP hs

end MilnorFibres.AuditSolution
