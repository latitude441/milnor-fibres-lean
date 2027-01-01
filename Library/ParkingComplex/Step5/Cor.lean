/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main

@[expose] public section

/-!
# When the middle term of an exact sequence is zero

HAND PROOF. Let `P → M → H → Q → N` be exact at `M`, `H` and `Q`, with maps `σ`, `i`, `δ`, `σ'`. The theorem says that `H = 0` exactly when `σ` is
surjective and `σ'` is injective. If `H = 0`, then the kernel of `i` is all of `M`, so `σ` is surjective; and the kernel of `σ'` is the image of `δ`,
which is `0`. In the other direction, for `h ∈ H` the element `δ h` is in the kernel of `σ'`, so it is `0`; so `h = i(m)`, and `m = σ(p)` gives `h =
i(σ(p)) = 0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F5.Cor

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

theorem subsingleton_iff_of_exact {R P M H Q N : Type*} [Ring R] [AddCommGroup P] [AddCommGroup M]
    [AddCommGroup H] [AddCommGroup Q] [AddCommGroup N] [Module R P] [Module R M] [Module R H] [Module R Q]
    [Module R N] (σ : P →ₗ[R] M) (i : M →ₗ[R] H) (δ : H →ₗ[R] Q) (σ' : Q →ₗ[R] N)
    (h1 : LinearMap.range σ = LinearMap.ker i) (h2 : LinearMap.ker δ = LinearMap.range i)
    (h3 : LinearMap.range δ = LinearMap.ker σ') :
    Subsingleton H ↔ Function.Surjective σ ∧ Function.Injective σ' := by
  constructor
  · intro hH
    refine ⟨fun m => ?_, fun q₁ q₂ hq => ?_⟩
    · have hm : m ∈ LinearMap.ker i := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
      rw [← h1] at hm
      exact LinearMap.mem_range.mp hm
    · have hk : q₁ - q₂ ∈ LinearMap.ker σ' := by
        rw [LinearMap.mem_ker, map_sub, hq, sub_self]
      rw [← h3] at hk
      obtain ⟨h, hh⟩ := LinearMap.mem_range.mp hk
      have hδ : δ h = 0 := by rw [Subsingleton.elim h 0, map_zero]
      rw [hδ] at hh
      exact sub_eq_zero.mp hh.symm
  · rintro ⟨hs, hi⟩
    have key : ∀ h : H, h = 0 := by
      intro h
      have h4 : δ h ∈ LinearMap.ker σ' := by
        rw [← h3]
        exact LinearMap.mem_range.mpr ⟨h, rfl⟩
      have h5 : δ h = 0 := hi (by rw [LinearMap.mem_ker.mp h4, map_zero])
      have h6 : h ∈ LinearMap.range i := by
        rw [← h2]
        exact LinearMap.mem_ker.mpr h5
      obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp h6
      obtain ⟨p, rfl⟩ := hs m
      have h7 : σ p ∈ LinearMap.ker i := by
        rw [← h1]
        exact LinearMap.mem_range.mpr ⟨p, rfl⟩
      exact LinearMap.mem_ker.mp h7
    exact ⟨fun a b => (key a).trans (key b).symm⟩

end F5.Cor
