/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: PaperLib (github.com/google-deepmind/formal-papers), commit 91adefe6, file PaperLib/AlgebraicGeometry/SingularityTheory/DeRham.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.PaperLib.RingTheory.KrullDimension.PowerSeries
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.CohenMacaulay.Basic
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.CohenMacaulay.RegularSequence
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.MvPolynomial.RegularSequence
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.Regular.RegularSequence
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

@[expose] public section

section

open scoped BigOperators Polynomial
open CliffordAlgebra

namespace Brieskorn

section DeRham

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {m : ℕ}

end DeRham

end Brieskorn

/-- In a Cohen–Macaulay Noetherian local ring `(R, 𝔪)` of Krull dimension `d`, any `g : Fin d → R`
in `𝔪` whose ideal span contains `𝔪 ^ N` forms an `R`-regular sequence. -/
theorem RingTheory.Sequence.isRegular_ofFn_of_maximalIdeal_pow_le {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {d N : ℕ} (hCM : Module.IsCohenMacaulay R R)
    (hdim : ringKrullDim R = d) {g : Fin d → R} (hg : ∀ i, g i ∈ IsLocalRing.maximalIdeal R)
    (hpow : IsLocalRing.maximalIdeal R ^ N ≤ Ideal.span (Set.range g)) :
    RingTheory.Sequence.IsRegular R (List.ofFn g) := by
  refine hCM.isRegular_of_le_radical ?_ ?_ ?_
  · intro r hr; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact hg i
  · intro x hx
    exact ⟨N, Ideal.mem_sup_left (by rw [Ideal.ofList_ofFn]; exact hpow (Ideal.pow_mem_pow hx N))⟩
  · rw [List.length_ofFn, Module.supportDim_self_eq_ringKrullDim, hdim]

namespace Brieskorn

section KoszulDivision

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

end KoszulDivision

end Brieskorn
