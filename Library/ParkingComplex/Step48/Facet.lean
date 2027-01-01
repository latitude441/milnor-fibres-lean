/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.Gamma

@[expose] public section

/-!
# Facets of the noncrossing complex

HAND PROOF. Let `f` be a face of the complex `gammaJV`, that is, a set of almost positive roots whose reflections, multiplied in the order of the
levels, give an element `u` with `u ≤_T c` and `ℓ_T(u) = |f|`. The theorem `facet` says that `|f| ≤ n`, with equality exactly when `u = c`. The bound
is `ℓ_T(u) ≤ n`. If `|f| = n`, then `ℓ_T(u⁻¹ c) = ℓ_T(c) - ℓ_T(u) = n - n = 0`, so `u = c`. If `u = c`, then `|f| = ℓ_T(c) = n`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.Facet

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaJV χ) :
    f.card ≤ Fintype.card B ∧ (f.card = Fintype.card B ↔ jvProd χ f = χ.prod true * χ.prod false) := by
  obtain ⟨-, hle, hlen⟩ := (Gamma.mem_gammaJV χ f).1 hf
  have hn := RlApi.reflLength_le_card cs (jvProd χ f)
  have hc := Ncc.reflLength_cox cs χ
  refine ⟨by omega, ?_, ?_⟩
  · intro hcard
    rw [RlApi.absLe_iff] at hle
    have h0 : reflLength cs ((jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) = 0 := by omega
    rw [RlApi.reflLength_eq_zero_iff, inv_mul_eq_one] at h0
    exact h0
  · intro h
    rw [← hlen, h, hc]

end F48.Facet
