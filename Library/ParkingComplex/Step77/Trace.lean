/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Bridge
public import Library.ParkingComplex.Step77.FaceGlue
public import Library.ParkingComplex.Step77.Ext
public import Library.ParkingComplex.Step77.Face
public import Library.ParkingComplex.Tool19.Main
public import Library.ParkingComplex.Tool38.Main
public import Library.ParkingComplex.Tool51.Main
public import Library.ParkingComplex.Step69.TV

@[expose] public section

/-!
# The trace estimates for each component

HAND PROOF. For a frame of a face and a component `C` of the roots of the stabiliser of `H` that `t` keeps: the trace of `t` on the span of `C` is at
most `2`, and at most `1` if no canonical simple root in `C` has three neighbours in `C`. Consider the product of `t` with the reflections of `t` that
belong to simple roots in `C`. If it moves a canonical simple root in `C`, `face_moved` gives absolute value at most `1`. If it fixes all of them, it
fixes their span, which contains `C`, and `face_fixed` gives the two bounds. The second theorem states this for all faces and frames of `w`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Tr

theorem face_bounds (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) (C : Set (Q.B →₀ ℝ))
    (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
    (hCt : ∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) :
    trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 2 ∧
      ((∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
          {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
            F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2) →
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 1) := by
  by_cases hmove : ∃ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
      sig Q.cs (prodOn Q.cs Q.chi (jZero Q.cs Q.chi false (aNodes Q w s) C) false * frameT Q w s) b ≠ b
  · have h1 := (abs_le.mp (Fc.face_moved hmulti Q w s hs fr C hC hCt hmove)).2
    exact ⟨by linarith, fun _ => h1⟩
  · have hfix : ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        sig Q.cs (prodOn Q.cs Q.chi (jZero Q.cs Q.chi false (aNodes Q w s) C) false * frameT Q w s) b = b := by
      intro b hb
      by_contra hne
      exact hmove ⟨b, hb, hne⟩
    have hspan := (HXT39.canon_basis Q.cs fr.H C hC (Ext.span26 Q.cs)).2.2
    have hle : Submodule.span ℝ (F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C) ≤
        LinearMap.eqLocus
          (sig Q.cs (prodOn Q.cs Q.chi (jZero Q.cs Q.chi false (aNodes Q w s) C) false * frameT Q w s))
          LinearMap.id := by
      rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.id_apply]
      exact hfix x hx
    have hall : ∀ b ∈ C,
        sig Q.cs (prodOn Q.cs Q.chi (jZero Q.cs Q.chi false (aNodes Q w s) C) false * frameT Q w s) b = b := by
      intro b hb
      have hb' := (hspan.ge.trans hle) (Submodule.subset_span hb)
      rw [LinearMap.mem_eqLocus, LinearMap.id_apply] at hb'
      exact hb'
    obtain ⟨h2, hpath, -⟩ := Fc.face_fixed hmulti Q w s hs fr C hC hCt hall
    exact ⟨h2, fun hdeg => (abs_le.mp (hpath hdeg)).2⟩

theorem trace_frames (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G) :
    PathTr Q w ∧ TripTr Q w := by
  constructor
  · intro s hs fr C hC hCt hdeg
    exact (face_bounds hmulti Q w s hs fr C hC hCt).2 hdeg
  · intro s hs fr C hC hCt
    exact (face_bounds hmulti Q w s hs fr C hC hCt).1

end Tr

end F77
