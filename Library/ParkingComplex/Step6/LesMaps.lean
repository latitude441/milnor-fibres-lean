/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step6.Defs

@[expose] public section

/-!
# The maps of the long sequence on representatives

HAND PROOF. The theorem `lesMapFacts_of` gives the values of the three maps of the homology sequence of a pair `A ⊆ B` on classes: the class of a
cycle `z` of `A` goes to the class of `z` extended by zero; the class of a cycle of `B` goes to the class of its restriction to `B \ A`; and the class
of a relative cycle `x` goes to the class of the boundary of its lift. The first two hold by definition. For the third one checks the two conditions
in the definition of the connecting map. The boundary of the lift of a relative cycle is a chain of `A`, and its boundary is `0` because `∂∂ = 0` and
extension by zero is injective. If `x` is the relative boundary of `y`, then the lift of `x` is the boundary of the lift of `y` minus a chain `a` of
`A`; so the boundary of the lift of `x` is `-∂a`, a boundary in `A`. The rule `∂∂ = 0` and the rules for chains are hypotheses here.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F6.LesMaps

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem connHom_mk_of_guard {A B : Finset (Finset V)} {m n : ℤ}
    (h : (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)), x ∈ LinearMap.range (relBd B A (m + 1) m) →
        connChain B A m n x ∈ LinearMap.range (bd A (n + 1) n)))
    (x : LinearMap.ker (relBd B A m (m - 1))) :
    connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, h.1 x x.2⟩ := by
  unfold connHom
  rw [dite_eq_left h]
  rfl

theorem lesMapFacts_of (hBB : BdBdProp V) (hS : SesFacts V) : LesMapFacts V := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hAB n z hz
    unfold inclHom
    rw [dite_eq_left ⟨hA, hAB⟩]
    rfl
  · intro A B hA hAB n z hz
    unfold relProjHom
    rw [dite_eq_left ⟨hA, hAB⟩]
    rfl
  · intro A B hA hB hAB m n hmn
    subst hmn
    have g1 : ∀ x ∈ LinearMap.ker (relBd B A (n + 1) (n + 1 - 1)),
        connChain B A (n + 1) n x ∈ LinearMap.ker (bd A n (n - 1)) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hl := hS.bd_lift A B (n + 1) n (n + 1 - 1) (by ring) x hx
      apply hS.ext_injective A B hAB (n - 1)
      rw [map_zero, ← bd_extZero hA.2 hAB, ← hl]
      exact hBB B hB.2 (n + 1) n (n - 1) _
    have g2 : ∀ x ∈ LinearMap.ker (relBd B A (n + 1) (n + 1 - 1)),
        x ∈ LinearMap.range (relBd B A (n + 1 + 1) (n + 1)) →
        connChain B A (n + 1) n x ∈ LinearMap.range (bd A (n + 1) n) := by
      intro x _ hxr
      obtain ⟨y, rfl⟩ := hxr
      have hx' : relBd B A (n + 1 + 1) (n + 1) y =
          relProj B A (n + 1) (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y)) :=
        hS.relBd_eq A B _ _ y
      have hdec := hS.decomp A B (n + 1) (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y))
      have he : extZero (B \ A) B (n + 1) (relBd B A (n + 1 + 1) (n + 1) y) =
          bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y) -
            extZero A B (n + 1) (extZero B A (n + 1)
              (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y))) := by
        rw [hx']
        exact eq_sub_of_add_eq' hdec.symm
      refine ⟨-(extZero B A (n + 1) (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y))), ?_⟩
      show _ = extZero B A n (bd B (n + 1) n
        (extZero (B \ A) B (n + 1) (relBd B A (n + 1 + 1) (n + 1) y)))
      rw [he, map_sub, hBB B hB.2 (n + 1 + 1) (n + 1) n _, bd_extZero hA.2 hAB, zero_sub, map_neg,
        map_neg, hS.res_ext A B hAB]
    exact ⟨g1, fun x _ => connHom_mk_of_guard ⟨g1, g2⟩ x⟩

end F6.LesMaps
