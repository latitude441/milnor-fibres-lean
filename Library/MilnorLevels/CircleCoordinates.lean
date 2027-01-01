/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step74.Basic

@[expose] public section

/-!
# The cones of a complete fan are closed

HAND PROOF. Let `c` be a finite set of rays that are linearly independent. The map that sends coefficients to the combination of the rays is linear and injective, so it has a linear left inverse; extended by `0` it is a linear map `g` on the whole space that
gives the coordinates along the cone (`exists_coord`). A point `x` is in the cone if and only if `x = ∑ g(x)_a ρ_a` and all `g(x)_a ≥ 0`. A linear map on a finite-dimensional space is continuous, so these conditions define a closed set (`cone_closed`).

FIDELITY. This is a support file; it states no printed result.
-/

namespace CIRCLELIFT

open Finset F1 F16 F74 Module Topology Filter

section Fan

open scoped Classical

variable {U ι W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [LinearOrder ι] [Group W] [Fintype W] {ρ : ι → U} {Φ : Finset (Finset ι)}
  {half : ι → Bool} {b : Bool} {A : W → ι → ι} {L : W → U →ₗ[ℝ] U} {D : U → U}

/-- the coordinates along a cone, extended to the whole space -/
theorem exists_coord {c : Finset ι} (hI : LinearIndependent ℝ fun a : c => ρ (a : ι)) :
    ∃ g : U →ₗ[ℝ] (ι → ℝ), ∀ l : ι → ℝ, ∀ a ∈ c, g (∑ b ∈ c, l b • ρ b) a = l a := by
  let T : (c → ℝ) →ₗ[ℝ] U := Fintype.linearCombination ℝ fun a : c => ρ (a : ι)
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2 hI.fintypeLinearCombination_injective
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hT
  refine ⟨LinearMap.pi fun a => if h : a ∈ c then LinearMap.proj (⟨a, h⟩ : c) ∘ₗ g else 0, fun l a ha => ?_⟩
  have h1 : ∑ b ∈ c, l b • ρ b = T fun b : c => l b := by
    rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort c fun b => l b • ρ b]
  rw [h1, LinearMap.pi_apply, dif_pos ha, LinearMap.comp_apply, show g (T fun b : c => l b) = fun b : c => l b from LinearMap.congr_fun hg _]
  rfl

theorem cone_closed (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {c : Finset ι} (hc : c ∈ Φ) : IsClosed (coneOf ρ c) := by
  obtain ⟨g, hg⟩ := exists_coord (hF.2.2.1 c hc)
  have cg : Continuous g := g.continuous_of_finiteDimensional
  have e : coneOf ρ c = {x | x = ∑ a ∈ c, g x a • ρ a} ∩ ⋂ a ∈ c, {x | 0 ≤ g x a} := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨?_, Set.mem_iInter₂.2 fun a ha => ?_⟩
      · change _ = _
        exact Finset.sum_congr rfl fun a ha => by rw [hg l a ha]
      · change 0 ≤ g (∑ b ∈ c, l b • ρ b) a
        rw [hg l a ha]; exact hl a ha
    · rintro ⟨h1, h2⟩
      exact ⟨g x, fun a ha => Set.mem_iInter₂.1 h2 a ha, h1⟩
  rw [e]
  have cga : ∀ a, Continuous fun x => g x a := fun a => (continuous_apply a).comp cg
  refine (isClosed_eq continuous_id (by fun_prop : Continuous fun x => ∑ a ∈ c, g x a • ρ a)).inter ?_
  exact isClosed_biInter fun a _ => isClosed_le continuous_const ((continuous_apply a).comp cg)

end Fan

end CIRCLELIFT
