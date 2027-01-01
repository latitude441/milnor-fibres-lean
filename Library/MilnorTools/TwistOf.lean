/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GDfFaithful
public import Library.MilnorTools.BetOntoOf
public import Library.MilnorTools.IsoOfBij
public import Library.MilnorTools.BjZeroSrc
public import Library.MilnorTools.KapDArrow
public import Library.MilnorTools.SubEiMem
public import Library.MilnorTools.NoLoop
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# Spherical twists from their inputs

HAND PROOF. (1) `absInv`: a quasi-inverse of a linear triangulated equivalence is linear and triangulated. (2) `qinv_of`: let `J_i` be the ideal of the elements without the trivial path at the node `i`. The functor `M ↦ M J_i` is an equivalence on the finite part of the homotopy category. Let `Φ` be its quasi-inverse.
(3) `input`: for a quiver without oriented cycles the inputs hold: the simple modules generate, the functor keeps the finite part, it is bijective on the maps from the projective modules, and it is essentially surjective. Each input is a theorem of the library. (4) `twist_of`: with the hypothesis `ISTWSO`, that such a quasi-inverse satisfies the triangle of a twist, `Φ` is a spherical twist in the simple module `S_i`.
(5) `unit_of`: each simple object at `i` is isomorphic to `S_i`, so the result holds for it. An orientation of the Coxeter graph of a finite group has no oriented cycle.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace K8A

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra TWIST

section Abs

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- the quasi-inverse of a triangulated `ℂ`-linear equivalence, with a natural isomorphism `Φ ⋙ G ≅ 𝟭` -/
theorem absInv (G : C ⥤ C) [G.IsEquivalence] [G.Additive] [G.Linear ℂ] [G.CommShift ℤ] [G.IsTriangulated] :
    ∃ Φ : C ⥤ C, Φ.IsEquivalence ∧ (∃ _ : Φ.Additive, Φ.Linear ℂ) ∧ (∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated) ∧ Nonempty (Φ ⋙ G ≅ 𝟭 C) := by
  have h1 : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
  have h2 : G.asEquivalence.functor.Linear ℂ := inferInstanceAs (G.Linear ℂ)
  let h3 : G.asEquivalence.functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
  have h4 : G.asEquivalence.functor.IsTriangulated := inferInstanceAs G.IsTriangulated
  let h5 : G.asEquivalence.inverse.CommShift ℤ := G.asEquivalence.commShiftInverse ℤ
  have h6 : G.asEquivalence.CommShift ℤ := G.asEquivalence.commShift_of_functor ℤ
  have h7 : G.asEquivalence.toAdjunction.CommShift ℤ := h6
  exact ⟨G.asEquivalence.inverse, inferInstance, ⟨inferInstance, inferInstance⟩, ⟨h5, G.asEquivalence.toAdjunction.isTriangulated_rightAdjoint⟩, ⟨G.asEquivalence.counitIso⟩⟩

end Abs

section Quiver

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 1 holds: the instances of `GF` -/
theorem tri (i : Q) : TWIST.TRI i := ⟨inferInstance, inferInstance⟩

theorem qinv_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hS : STAB Q) (hF : FFD i) (hE : ESS Q) : ∃ Φ : DQ Q ⥤ DQ Q, IsQInv i Φ := by
  have hs : StabAt i := hS i hl
  have := GD_equiv i hs hF (hE i hl hF)
  obtain ⟨Φ, h1, h2, h3, ⟨e⟩⟩ := absInv (GD i hs)
  exact ⟨Φ, h1, h2, h3, ⟨(Functor.isoWhiskerRight e (inD Q) : (Φ ⋙ GD i hs) ⋙ inD Q ≅ 𝟭 _ ⋙ inD Q)⟩⟩

variable (Q) in
def ISTWSO : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → BASIS Q → FFPD i → FAM Q → ∀ Φ : DQ Q ⥤ DQ Q, IsQInv i Φ → IsTwist (So Q i) Φ

theorem sims (i : Q) (hl : IsEmpty (i ⟶ i)) : TWGEN.SIM i := (GSI.gsd i hl (So Q i) (isSimpleAt_So i)).2.2

theorem input (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) : INPUT Q :=
  have g : GENS Q := TWGEN.gens hQ
  have s : STAB Q := STAB6.stab g TWGEN.cells tri
  ⟨fun i _ => tri i, unitProof_BASIS Q, keys, g, s, TWGEN.ess hQ tri s sims, fun i hi => ffd keys TWGEN.cells g i hi⟩

/-- a spherical twist in `S_i` at each node without a loop, from the inputs and step 9 (b) -/
theorem twist_of (hT : ISTWSO Q) (h : INPUT Q) (i : Q) (hl : IsEmpty (i ⟶ i)) : ∃ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ := by
  obtain ⟨-, h9, hK, hG, h6, h8, h7⟩ := h
  obtain ⟨Φ, hΦ⟩ := qinv_of i hl h6 (h7 i hl) h8
  exact ⟨Φ, hT i hl h9 (fun F => ffp_all hK hG i hl i F) fam_of Φ hΦ⟩

end Quiver

def UNIT_TWIST : Prop :=
  (∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ (i : B) (p : Quiver.Path i i), p.length = 0) →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ)

theorem unit_of (hT : ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)], ISTWSO Q) : UNIT_TWIST :=
  TWIST10.unit_of_So fun Q _ _ _ hQ i => twist_of (hT Q) (input hQ) i (TWIST10.no_loop hQ i)

end K8A

end
