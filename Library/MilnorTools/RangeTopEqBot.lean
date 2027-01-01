/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EndpointOrder

@[expose] public section

/-!
# The homology of a Cohen-Macaulay complex

HAND PROOF of `homology_of_isCM`. Let `Δ` be a finite complex of dimension `d`.
1. There is no face of dimension larger than `d` (`faces_eq_empty`). So the chain groups above `d`, and the homology above `d`, are `0`.
2. The boundary map from degree `d + 1` to degree `d` is `0`. So the homology in degree `d` is the kernel of the boundary map from degree `d` to degree `d - 1` (`topEquiv`). This is a subgroup of a free group of finite rank, so it is free of finite rank.
3. The link of the empty face is `Δ`. So the Cohen-Macaulay condition for the empty face says that the homology of `Δ` is `0` in each degree below `d`.

FIDELITY. This is a support file. It states no printed result. `UNIT_SPHH` is a definition: it states the conclusion for the complexes `K(F, w)`, and this file does not prove it.
-/

namespace SPHH

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

def UNIT_SPHH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M →
    ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
      (∀ i : ℤ, i ≠ dim (Kfw cs χ F w) → Subsingleton (homology (Kfw cs χ F w) i)) ∧
      Module.Free ℤ (homology (Kfw cs χ F w) (dim (Kfw cs χ F w))) ∧
      Module.Finite ℤ (homology (Kfw cs χ F w) (dim (Kfw cs χ F w)))

end SPHH

namespace HXSPHHAux

open F1

section Gen

variable {V : Type*} [LinearOrder V]

theorem link_empty (Δ : Finset (Finset V)) : link Δ ∅ = Δ := by
  ext t
  simp [link]

theorem faces_eq_empty (Δ : Finset (Finset V)) {i : ℤ} (hi : dim Δ < i) : faces Δ i = ∅ := by
  apply Finset.filter_false_of_mem
  intro s hs hc
  have h1 : s.card ≤ Δ.sup Finset.card := Finset.le_sup (f := Finset.card) hs
  have h2 : ((s.card : ℕ) : ℤ) ≤ ((Δ.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast h1
  unfold dim at hi
  omega

theorem isEmpty_faces (Δ : Finset (Finset V)) {i : ℤ} (hi : dim Δ < i) : IsEmpty (faces Δ i) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs⟩ := x
  rw [faces_eq_empty Δ hi] at hs
  simp at hs

theorem subsingleton_chains (Δ : Finset (Finset V)) {i : ℤ} (hi : dim Δ < i) : Subsingleton (Chains Δ i) := by
  have := isEmpty_faces Δ hi
  infer_instance

theorem subsingleton_homology_high (Δ : Finset (Finset V)) {i : ℤ} (hi : dim Δ < i) :
    Subsingleton (homology Δ i) := by
  have := subsingleton_chains Δ hi
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
      congr 1
      exact Subtype.ext (Subsingleton.elim _ _)

theorem range_top_eq_bot (Δ : Finset (Finset V)) :
    LinearMap.range (bd Δ (dim Δ + 1) (dim Δ)) = ⊥ := by
  have := subsingleton_chains Δ (i := dim Δ + 1) (by omega)
  rw [LinearMap.range_eq_bot]
  refine LinearMap.ext fun x => ?_
  rw [Subsingleton.elim x 0]
  simp

theorem comap_top_eq_bot (Δ : Finset (Finset V)) :
    (LinearMap.range (bd Δ (dim Δ + 1) (dim Δ))).comap (LinearMap.ker (bd Δ (dim Δ) (dim Δ - 1))).subtype = ⊥ := by
  rw [range_top_eq_bot, Submodule.comap_bot, Submodule.ker_subtype]

noncomputable def topEquiv (Δ : Finset (Finset V)) :
    homology Δ (dim Δ) ≃ₗ[ℤ] LinearMap.ker (bd Δ (dim Δ) (dim Δ - 1)) :=
  Submodule.quotEquivOfEqBot _ (comap_top_eq_bot Δ)

theorem top_free_finite (Δ : Finset (Finset V)) :
    Module.Free ℤ (homology Δ (dim Δ)) ∧ Module.Finite ℤ (homology Δ (dim Δ)) := by
  haveI : Module.Finite ℤ (LinearMap.ker (bd Δ (dim Δ) (dim Δ - 1))) := inferInstance
  haveI : Module.Free ℤ (LinearMap.ker (bd Δ (dim Δ) (dim Δ - 1))) := inferInstance
  exact ⟨Module.Free.of_equiv (topEquiv Δ).symm, Module.Finite.equiv (topEquiv Δ).symm⟩

/-- Homology of a Cohen-Macaulay complex: concentrated in the top degree, free of finite rank there. -/
theorem homology_of_isCM (Δ : Finset (Finset V)) (h : IsCM Δ) :
    (∀ i : ℤ, i ≠ dim Δ → Subsingleton (homology Δ i)) ∧
      Module.Free ℤ (homology Δ (dim Δ)) ∧ Module.Finite ℤ (homology Δ (dim Δ)) := by
  refine ⟨fun i hi => ?_, top_free_finite Δ⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have := h.2 ∅ h.1.1 i (by rwa [link_empty])
    rwa [link_empty] at this
  · exact subsingleton_homology_high Δ hgt

end Gen

end HXSPHHAux
