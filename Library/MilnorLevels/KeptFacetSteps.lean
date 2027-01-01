/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FacetRank
public import Library.KeptPolygonExact.FacetFix

@[expose] public section

noncomputable section

open PT4.G (Cls cl FaceAs)

open PU6 (IsPolytope IsCombIso)

open PT4.Grp (combAut)

open PT4Fin (hom)

namespace CONN

/-- Proposition 10.5, the injectivity.
HAND PROOF. τ⁻¹σ fixes all vertices of a facet; such an automorphism is 1 (`PT4.Kl.fix_facet`).
FIDELITY. `β` is only a map of the names here. -/
theorem kept_facet {I V : Type} [Finite V] {r : ℕ} {q : I → Fin r → ℝ} {v : V → Fin (r + 1) → ℝ} {e : I → V} (hv : IsPolytope v) (h : ∃ G : PT4.G.Real q, FaceAs G.1 v e) (σ τ : combAut v) (β : I → I)
    (hσ : ∀ i, (σ : Equiv.Perm V) (e i) = e (β i)) (hτ : ∀ i, (τ : Equiv.Perm V) (e i) = e (β i)) : σ = τ := by
  let _ := Fintype.ofFinite V
  obtain ⟨G, hG⟩ := h
  have hF : PT4Fin.IsFacet v (Set.range e) := (PT4.Cut.facet_rk hv _).2 ⟨hG.2.1, PT4.GConv.rk_marked G.2.1 hG⟩
  have h1 : ((τ⁻¹ * σ : combAut v) : Equiv.Perm V) = 1 := PT4.Kl.fix_facet hv hF (show IsCombIso v v _ from (τ⁻¹ * σ).2) (by
    rintro _ ⟨i, rfl⟩
    show (τ : Equiv.Perm V)⁻¹ ((σ : Equiv.Perm V) (e i)) = e i
    rw [hσ, ← hτ]; exact Equiv.symm_apply_apply _ _)
  have h2 : τ⁻¹ * σ = 1 := Subtype.ext h1
  exact (inv_mul_eq_one.1 h2).symm

end CONN

end
