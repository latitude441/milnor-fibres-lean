/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Bridge
public import Library.ParkingComplex.Step77.FaceGlue
public import Library.ParkingComplex.Step77.Ext
public import Library.ParkingComplex.Tool19.Main
public import Library.ParkingComplex.Tool38.Main

@[expose] public section

/-!
# The trace on a component of a face

HAND PROOF. Let `t` be the product of the reflections of a frame of a face and `C` a component of the roots of the stabiliser of `H` that `t` keeps.
Let `J_0` be the nodes of the colour whose simple roots are in `C` and which are not fixed by the face. After the reflections of `J_0` are removed,
the rest of `t` permutes the canonical simple roots in `C`. (1) `face_moved`: if this permutation moves some canonical simple root, the trace of `t`
on the span of `C` has absolute value at most `1`. (2) `face_fixed`: if it moves no root of `C`, the trace is at most `2`; it has absolute value at
most `1` if no canonical simple root of `C` has three neighbours. Both are the general theorems of an earlier file on traces; here the inputs are
supplied: the roots of `C` have the coordinate `0` at the fixed nodes, the canonical simple roots are a basis and form a tree with small degrees, and
the counts for trees.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Fc

theorem face_hJ0 (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (C : Set (Q.B →₀ ℝ)) :
    ∀ j, j ∈ jZero Q.cs Q.chi false (aNodes Q w s) C ↔
      Q.chi.colour j = false ∧ j ∉ aNodes Q w s ∧ simpleRoot j ∈ C := by
  intro j
  simp only [jZero, Finset.mem_filter, Finset.mem_univ, true_and]

theorem face_hCI (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    (C : Set (Q.B →₀ ℝ)) (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C) :
    ∀ b ∈ C, ∀ i ∈ aNodes Q w s, b i = 0 :=
  fun b hb => Br.t53_comp_vanish_A Q w s fr b (hC.2.1 hb)

theorem face_moved (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) (C : Set (Q.B →₀ ℝ))
    (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
    (hCt : ∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C)
    (hmove : ∃ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
      sig Q.cs (prodOn Q.cs Q.chi (jZero Q.cs Q.chi false (aNodes Q w s) C) false * frameT Q w s) b ≠ b) :
    |trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C)| ≤ 1 := by
  exact HXT39.trace_moved Q.cs Q.irr Q.chi false (aNodes Q w s) fr.H C
    (jZero Q.cs Q.chi false (aNodes Q w s) C) hC (face_hJ0 Q w s C) hCt (face_hCI Q w s fr C hC)
    (hmulti Q w s hs fr C hC hCt (jZero Q.cs Q.chi false (aNodes Q w s) C) (face_hJ0 Q w s C))
    (Ext.n34 Q.cs Q.chi) (Ext.span26 Q.cs) (Ext.tree26 Q.cs) (Ext.deg26 Q.cs)
    (fun w0 J0 Y U hY hJ0U hneg hU => HXT19.cancel_trace Q.cs Q.chi w0 J0 Y U hY hJ0U hneg hU)
    (Ext.pos20 Q.cs Q.chi) (Ext.fix20 Q.cs Q.chi)
    HXT38.trace_perm_on HXT38.fixed_classes_trace hmove

theorem face_fixed (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) (C : Set (Q.B →₀ ℝ))
    (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
    (hCt : ∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C)
    (hall : ∀ b ∈ C,
      sig Q.cs (prodOn Q.cs Q.chi (jZero Q.cs Q.chi false (aNodes Q w s) C) false * frameT Q w s) b = b) :
    trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 2 ∧
      ((∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
          {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
            F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2) →
        |trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C)| ≤ 1) ∧
      (∀ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b0 ∧
            F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard →
        (∀ j ∈ jZero Q.cs Q.chi false (aNodes Q w s) C, b0 ≠ simpleRoot j) →
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0) := by
  exact HXT39.trace_fixed_all Q.cs Q.irr Q.chi false (aNodes Q w s) fr.H C
    (jZero Q.cs Q.chi false (aNodes Q w s) C) hC (face_hJ0 Q w s C) hCt (face_hCI Q w s fr C hC)
    (hmulti Q w s hs fr C hC hCt (jZero Q.cs Q.chi false (aNodes Q w s) C) (face_hJ0 Q w s C))
    (Ext.n34 Q.cs Q.chi) (Ext.span26 Q.cs) (Ext.tree26 Q.cs) (Ext.deg26 Q.cs) (Ext.no222 Q.cs)
    (fun w0 J0 Y U hY hJ0U hneg hU => HXT19.cancel_trace Q.cs Q.chi w0 J0 Y U hY hJ0U hneg hU)
    Ext.path24 Ext.two24 Ext.centre24 hall

end Fc

end F77
