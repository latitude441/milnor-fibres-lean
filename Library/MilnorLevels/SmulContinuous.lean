/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.NamelessIntro

@[expose] public section

/-!
# The automorphisms act by continuous maps on the space of classes

HAND PROOF. An automorphism permutes the points of a realization, so on the realizations each coordinate of the image is a coordinate of the source, and the map is continuous. It respects the classes, so the map of the quotient is continuous.

FIDELITY. This is a support file; it states no printed result.
-/

open Module PT4.G Set Topology

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Syd (Ed pE IsMirror NoFix)

open PT4.Grp (combAut)

namespace PL.N1

section forget

variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ)

variable {v}

/-- each automorphism acts by a continuous map (so by a homeomorphism) -/
theorem smul_cont (σ : combAut v) : Continuous fun c : Cls v => σ • c := by
  have h : Continuous (PT4.Cor.rn σ : PT4.G.Real v → PT4.G.Real v) := by
    refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
    have e : (fun w : PT4.G.Real v => (PT4.Cor.rn σ w).1 a) = fun w => w.1 (σ.1.symm a) := funext fun w => PT4.Cor.rn_apply' σ w a
    exact e ▸ (continuous_apply (σ.1.symm a)).comp continuous_subtype_val
  exact Continuous.quotient_map' h _

end forget

end PL.N1
