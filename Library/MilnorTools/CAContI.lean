/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftMem

@[expose] public section

/-!
# The chart of a facet has a continuous inverse

HAND PROOF. A flat piecewise linear structure `P` gives each point `z` two families of coordinates, `ψ(z)` and `φ(z)`, both nonnegative, and `z = ∑ ψ_a r¹_a + ∑ φ_b r²_b`. The chart at the facet `A` is `Q(z) = (ψ(z) on A, G^A φ(z))`. The theorem `jexc` makes a continuous map
`j` that inverts it. (1) `loc_ex` gives a continuous map `κ` that inverts `φ ↦ G^A φ`: for each `y` there is a facet `B` linked with `A` such that `κ(y) ≥ 0` has its support in `B` and `y_a = ∑_b g_ab κ(y)_b`. (2) Put `j(p, y) = ∑_(a ∈ A) p_a r¹_a + ∑_b κ(y)_b r²_b`. It is
continuous, because it is a finite sum of continuous terms. (3) Let `p ≥ 0`. The two families `p` and `κ(y)` have their supports in the linked facets `A` and `B`, so by the uniqueness of the coordinates (`P.uni`) they are the coordinates of `j(p, y)`. So `Q(j(p, y)) = (p, y)`.
(4) If `z` is in the cell of `(A, B)`, then `κ(G^A φ(z)) = φ(z)` by the uniqueness in `loc_ex`, and the sum in (2) is the expansion of `z`. So `j(Q(z)) = z`. The only hypotheses are the continuity of `ψ` and `φ`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace COVA

open FLATCHARTS FLATCHARTS.PM

section Top

variable {X E T U : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]

variable {P : PM X E} {K : Set (T × T)} {β : T × T → U} {G : E → U} {l : ℝ → U → U}

/-- the inverse of the chart at `A` -/
theorem jexc (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {A : Finset X} (hA : A ∈ P.F) : ∃ (j : (A → ℝ) × (A → ℝ) → E) (κ : (A → ℝ) → X → ℝ), Continuous j ∧ (∀ i, Continuous fun y => κ y i) ∧
    (∀ q, (∀ a, 0 ≤ q.1 a) → (∃ B, P.At (j q) A B) ∧ Q P A (j q) = q ∧ P.phi (j q) = κ q.2) ∧ ∀ z B, P.At z A B → j (Q P A z) = z := by
  classical
  obtain ⟨κ, k1, k2, k3⟩ := loc_ex hA
  let p : (A → ℝ) → X → ℝ := fun q a => if h : a ∈ A then q ⟨a, h⟩ else 0
  have hp : ∀ i, Continuous fun q => p q i := fun i => by
    by_cases h : i ∈ A
    · simp only [p, dite_eq_left h]; exact continuous_apply _
    · simp only [p, dite_eq_right h]; exact continuous_const
  let j : (A → ℝ) × (A → ℝ) → E := fun q => ∑ a ∈ A, p q.1 a • P.r1 a + ∑ b ∈ P.V, κ q.2 b • P.r2 b
  have hj : Continuous j := (continuous_finsetSum _ fun a _ => ((hp a).comp continuous_fst).smul continuous_const).add
    (continuous_finsetSum _ fun b _ => ((k1 b).comp continuous_snd).smul continuous_const)
  have key : ∀ q, (∀ a, 0 ≤ q.1 a) → ∃ B, P.At (j q) A B ∧ P.psi (j q) = p q.1 ∧ P.phi (j q) = κ q.2 ∧ ∀ a : A, q.2 a = ∑ b ∈ B, P.g A a b * κ q.2 b := fun q hq => by
    obtain ⟨h0, B, hB, h1, h2⟩ := k2 q.2
    have h3 : ∀ i, i ∉ A → p q.1 i = 0 := fun i hi => dite_eq_right hi
    have h4 := P.uni hB (p q.1) (κ q.2) (fun i => by by_cases h : i ∈ A; · simp only [p, dite_eq_left h]; exact hq _
                                                     · simp only [p, dite_eq_right h]; exact le_rfl) h0 h3 h1 (j q) (by
      show _ + _ = _ + _
      rw [sum_V (P.lkF hB).2 fun i hi => by rw [h1 i hi, zero_smul]])
    exact ⟨B, ⟨hB, fun i hi => by rw [h4.1, h3 i hi], fun i hi => by rw [h4.2, h1 i hi]⟩, h4.1, h4.2, h2⟩
  refine ⟨j, κ, hj, k1, fun q hq => ?_, fun z B hz => ?_⟩
  · obtain ⟨B, h1, h2, h3, h4⟩ := key q hq
    refine ⟨⟨B, h1⟩, Prod.ext (funext fun a => ?_) (funext fun a => ?_), h3⟩
    · show P.psi (j q) a = q.1 a
      rw [h2]; simp only [p, dite_eq_left a.2]
    · show P.im A (j q) a = q.2 a
      rw [im_eq h1, h3, h4 a]
  · have h1 : κ (Q P A z).2 = P.phi z := k3 _ B _ hz.1 (P.phi0 z) hz.2.2 fun a => im_eq hz A a
    show ∑ a ∈ A, p (Q P A z).1 a • P.r1 a + ∑ b ∈ P.V, κ (Q P A z).2 b • P.r2 b = z
    rw [h1, sum_V (P.lkF hz.1).2 fun i hi => by rw [hz.2.2 i hi, zero_smul], Finset.sum_congr rfl fun a ha => by rw [show p (Q P A z).1 a = P.psi z a from dite_eq_left ha]]
    exact hz.eq.symm

end Top

end COVA
