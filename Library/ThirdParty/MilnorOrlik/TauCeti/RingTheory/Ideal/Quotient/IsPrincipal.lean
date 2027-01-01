/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/Ideal/Quotient/IsPrincipal.lean.
module

public import Mathlib

@[expose] public section

section

open Ideal

variable {R : Type*} [CommRing R]

/-- Let `x` be an element of the Jacobson radical of `R` and `𝔮 ⊆ (x)` a finitely generated prime
ideal not containing `x`. Then `𝔮 = 0`. -/
theorem Ideal.IsPrime.eq_bot_of_le_span_singleton {q : Ideal R} (hq : q.IsPrime) (hfg : q.FG)
    {x : R} (hx : x ∈ (⊥ : Ideal R).jacobson) (hxq : x ∉ q) (hle : q ≤ span {x}) : q = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (span {x}) q hfg (fun y hy ↦ ?_)
    ((span_singleton_le_iff_mem _).mpr (by simpa only [Ideal.jacobson_bot] using hx))
  obtain ⟨z, rfl⟩ := mem_span_singleton'.mp (hle hy)
  have hz : z ∈ q := (hq.mem_or_mem hy).resolve_right hxq
  rw [mul_comm, ← smul_eq_mul]
  exact Submodule.smul_mem_smul (mem_span_singleton_self x) hz
