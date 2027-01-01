/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Step72.Basic
public import Library.ParkingComplex.Step73.Main
public import Mathlib.LinearAlgebra.Trace
public import Library.ParkingComplex.Step73.MainOpt
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step72.Main

@[expose] public section

/-!
# The involution of a frame inside a component

HAND PROOF. Let two frames of faces, one for each colour, have the elements `g` and `g' = x g x⁻¹`, and let the bound for the first be attained at a
component `C_0`, where the trace of its involution `t` is `2`. The theorem `r2Inner` says that on `C_0`, and on its image `C' = x C_0`, the involution
of the frame acts as the product of its reflections in simple roots of the component. (1) `sat_inner`: if `t` times this product moved a canonical
simple root of `C_0`, the trace would have absolute value at most `1` (a hypothesis); so it fixes the canonical simple roots, which span `C_0`. (2)
Call an element inner if on the span of the component it acts as an element of the reflection group of the component; the inner elements form a
subgroup, and conjugation by `x` carries the subgroup for `C_0` to that for `C'`. By (1) `t` is inner. An element that fixes the space `H` of the
frame is inner (`inner_restrict`), because it is a product of reflections in roots of the component or orthogonal to it; so `t g` is inner, and so is
`g`. Then `g'` is inner for `C'`, and `t' g'` also, so `t'` is inner. (3) `inner_of_restrict`: `t'` times the product of its reflections in simple
roots of `C'` keeps the positive roots of `C'` positive, and it acts as an element of the reflection group of `C'`; such an element is the identity.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT101

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable abbrev sig (cs : CoxeterSystem M W) (w : W) : Module.End ℝ (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs w

/-- `prodOn cs χ J b`: the product of the simple reflections `s_j`, `j ∈ J`, of colour `b` (they commute). -/
noncomputable def prodOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) : W :=
  (J.filter (fun i => χ.colour i = b)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

open Classical in
noncomputable def trOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℝ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℝ U (f.restrict h) else 0

noncomputable def indOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (f + 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

noncomputable def nonrealOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (f * f - 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

end Defs

section Defs2

variable {B : Type}

def formGraph (M : CoxeterMatrix B) : SimpleGraph (B →₀ ℝ) :=
  SimpleGraph.fromRel fun x y => F16.CoxeterMatrix.geometricForm M x y ≠ 0

end Defs2

section Frame

structure FaceFrame (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) where
  /-- The sheet. -/
  u : Q.G
  /-- The labels: one cluster. -/
  f : Finset (Q.B →₀ ℝ)
  hf : f ∈ gammaC Q.chi
  hsheet : s.biUnion AtomOf.val =
    f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a)⟩ : CPFVtx Q.B))

open Classical in
noncomputable def aNodes (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) : Finset Q.B :=
  Finset.univ.filter fun i => Q.chi.colour i = false ∧ ∃ x ∈ s,
    F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A ∧ ∃ v ∈ x.val, v.root = -simpleRoot i

noncomputable def frameT (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) : Q.G :=
  F72.prodOn Q.cs Q.chi (Finset.univ \ aNodes Q w s) false

noncomputable def FaceFrame.g {Q : CoxFactor} {w : Q.G} {s : Finset (AtomOf (CPFVtx Q.B))}
    (fr : FaceFrame Q w s) : Q.G :=
  (fr.u * Q.chi.prod false)⁻¹ * w * (fr.u * Q.chi.prod false)

noncomputable def FaceFrame.H {Q : CoxFactor} {w : Q.G} {s : Finset (AtomOf (CPFVtx Q.B))}
    (fr : FaceFrame Q w s) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((fun a => F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) ''
    (fr.f : Set (Q.B →₀ ℝ)))

end Frame

section Helpers

set_option linter.unusedVariables false

def T53_comp_vanish_A : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (b : Q.B →₀ ℝ) (hb : b ∈ F73.rootsIn Q.cs (F73.fixer Q.cs fr.H)),
    ∀ i ∈ aNodes Q w s, b i = 0

def T39_trace_moved : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hN34 : ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hdeg26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3)
    (hcancel : ∀ (w : W) (J0 : Finset B) (Y : Bool) (U : Submodule ℝ (B →₀ ℝ)),
      (∀ j ∈ J0, χ.colour j = Y) → (∀ j ∈ J0, simpleRoot j ∈ U) →
      (∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U, sig cs w x ∈ U) →
      trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
        indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U)
    (hpos20 : ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs)
    (hfix20 : ∀ (J : Finset B) (Y : Bool) (J0 : Finset B) (hJ0 : ∀ j ∈ J0, j ∈ J ∧ χ.colour j = Y) (j : B)
      (hj : j ∈ J0), sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) = simpleRoot j)
    (htrace38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
      (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
      (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U),
      LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ))
    (hcls38 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (c : V) (hc : G.degree c ≤ 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
      (φ : G ≃g G) (hφ : ∃ v, φ v ≠ v) (s t : Finset V) (hst : ∀ v, φ v = v ↔ v ∈ s ∨ v ∈ t)
      (hdisj : Disjoint s t) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (ht : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y),
      |(t.card : ℤ) - s.card| ≤ 1)
    (hmove : ∃ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
      sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ≠ b),
    |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1

def T39_canon_basis : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard),
    (F73.canonSimple cs (F73.fixer cs U) ∩ C).Finite ∧
      LinearIndependent ℝ ((↑) : (F73.canonSimple cs (F73.fixer cs U) ∩ C : Set (B →₀ ℝ)) → B →₀ ℝ) ∧
      Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) = Submodule.span ℝ C

def T39_N34 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0

def T39_span26 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W),
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard

def T39_tree26 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W),
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree

def T39_deg26 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W),
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3

def T39_cancel : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ (w : W) (J0 : Finset B) (Y : Bool) (U : Submodule ℝ (B →₀ ℝ)),
      (∀ j ∈ J0, χ.colour j = Y) → (∀ j ∈ J0, simpleRoot j ∈ U) →
      (∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U, sig cs w x ∈ U) →
      trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
        indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U

def T39_pos20 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs

def T39_fix20 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ (J : Finset B) (Y : Bool) (J0 : Finset B) (hJ0 : ∀ j ∈ J0, j ∈ J ∧ χ.colour j = Y) (j : B)
      (hj : j ∈ J0), sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) = simpleRoot j

def T39_trace38 : Prop :=
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
      (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
      (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U),
      LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ)

def T39_cls38 : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (c : V) (hc : G.degree c ≤ 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
      (φ : G ≃g G) (hφ : ∃ v, φ v ≠ v) (s t : Finset V) (hst : ∀ v, φ v = v ↔ v ∈ s ∨ v ∈ t)
      (hdisj : Disjoint s t) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (ht : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y),
      |(t.card : ℤ) - s.card| ≤ 1

end Helpers

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def jZero [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Bool) (I : Finset B)
    (C : Set (B →₀ ℝ)) : Finset B :=
  Finset.univ.filter fun j => χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C

def InnerOn [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Bool) (I : Finset B)
    (C : Set (B →₀ ℝ)) : Prop :=
  ∀ b ∈ C, sig cs (prodOn cs χ (jZero cs χ Y I C) Y * prodOn cs χ (Finset.univ \ I) Y) b = b

end Defs

section FrameDefs

def SatComp (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    (C0 : Set (Q.B →₀ ℝ)) : Prop :=
  F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C0 ∧
      (∀ β ∈ C0, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C0) ∧
      (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0 ∧ c ≠ b0 ∧
          F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) ∧
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C0) = 2 ∧
      (∀ x ∈ Submodule.span ℝ C0, sig Q.cs fr.g x ∈ Submodule.span ℝ C0) ∧
      nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0) ∧
      F73.IsRootComponent Q.cs
        (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1))) C0

def MultiAFace : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
    (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
    ∀ J0 : Finset Q.B, (∀ j, j ∈ J0 ↔ Q.chi.colour j = false ∧ j ∉ aNodes Q w s ∧ simpleRoot j ∈ C) →
    ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) → ∀ j ∈ J0, b j = 0

def R2Inner : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    ∀ C0 : Set (Q.B →₀ ℝ), SatComp Q w s fr C0 →
    ∀ s' ∈ Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi Refl.S w, ∀ fr' : FaceFrame (F62.qSwap Q) w s',
    ∀ x : Q.G, fr'.g = x * fr.g * x⁻¹ →
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr'.H) (⇑(sig Q.cs x) '' C0) →
    (∀ β ∈ ⇑(sig Q.cs x) '' C0,
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT (F62.qSwap Q) w s') β ∈ ⇑(sig Q.cs x) '' C0) →
      InnerOn Q.cs Q.chi false (aNodes Q w s) C0 ∧
        InnerOn (F62.qSwap Q).cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0)

end FrameDefs

section Auxiliary

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma eq_on_span (f g : Module.End ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (h : ∀ b ∈ C, f b = g b) : ∀ v ∈ Submodule.span ℝ C, f v = g v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem b hb => exact h b hb
  | zero => simp only [map_zero]
  | add a b ha hb ia ib => simp only [map_add, ia, ib]
  | smul r a ha ia => simp only [map_smul, ia]

lemma orth_fixer_preserves [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (V : Submodule ℝ (B →₀ ℝ)) (y : W)
    (hy : y ∈ F73.fixer cs ((CoxeterMatrix.geometricForm M).orthogonal V))
    (v : B →₀ ℝ) (hv : v ∈ V) : sig cs y v ∈ V := by
  rw [← F73.RootApi.orthogonal_orthogonal cs V]
  intro z hz
  have he := F16.Glue.geometricForm_geometricRepresentation cs y z v
  rw [(F73.RootApi.mem_fixer_iff cs _ y).mp hy z hz] at he
  rw [he, F16.Glue.geometricForm_comm]
  exact hz v hv

noncomputable def innerSubgroup [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (V : Submodule ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := {p | ∃ y ∈ F73.fixer cs ((CoxeterMatrix.geometricForm M).orthogonal V),
    ∀ v ∈ V, sig cs p v = sig cs y v}
  one_mem' := ⟨1, Subgroup.one_mem _, fun _ _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨y, hy, hpy⟩ ⟨z, hz, hqz⟩
    refine ⟨y*z, Subgroup.mul_mem _ hy hz, ?_⟩
    intro v hv
    simp only [sig, F16.Glue.geometricRepresentation_mul_apply]
    rw [hqz v hv, hpy _ (orth_fixer_preserves cs V z hz v hv)]
  inv_mem' := by
    rintro p ⟨y, hy, hpy⟩
    refine ⟨y⁻¹, Subgroup.inv_mem _ hy, ?_⟩
    intro v hv
    apply F16.Glue.geometricRepresentation_apply_injective cs p
    rw [F16.Glue.geometricRepresentation_apply_inv_apply,
      hpy _ (orth_fixer_preserves cs V y⁻¹ (Subgroup.inv_mem _ hy) v hv),
      F16.Glue.geometricRepresentation_apply_inv_apply]

lemma component_reflection_inner (cs : CoxeterSystem M W) (C : Set (B →₀ ℝ))
    {b : B →₀ ℝ} (hb : b ∈ roots cs) (hbc : b ∈ C) :
    rootRefl cs b ∈ F73.fixer cs ((CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ C)) := by
  apply (F73.RootApi.rootRefl_mem_fixer_iff cs hb _).mpr
  intro v hv
  exact hv b (Submodule.subset_span hbc)

lemma jZero_mem [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Bool)
    (I : Finset B) (C : Set (B →₀ ℝ)) (j : B) :
    j ∈ jZero cs χ Y I C ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C := by
  classical
  simp only [jZero, Finset.mem_filter, Finset.mem_univ, true_and]

lemma jZero_product_inner [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (C : Set (B →₀ ℝ)) :
    prodOn cs χ (jZero cs χ Y I C) Y ∈
      F73.fixer cs ((CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ C)) := by
  classical
  unfold prodOn
  apply Subgroup.noncommProd_mem
  intro j hj
  rw [← F73.RootApi.rootRefl_simpleRoot cs j]
  exact component_reflection_inner cs C (F16.Glue.simpleRoot_mem_roots cs j)
    ((jZero_mem cs χ Y I C j).mp (Finset.mem_filter.mp hj).1).2.2

lemma component_simple (cs : CoxeterSystem M W) (P : Subgroup W) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs P C) (j : B) (hj : simpleRoot j ∈ C)
    (b : B →₀ ℝ) (hb : b ∈ C) : sig cs (cs.simple j) b ∈ C := by
  have hs : cs.simple j ∈ P := by
    rw [← F73.RootApi.rootRefl_simpleRoot cs j]
    exact (hC.2.1 hj).2
  have hbP := hC.2.1 hb
  have hp : sig cs (cs.simple j) b ∈ F73.rootsIn cs P :=
    ⟨Glue.geometricRepresentation_mem_roots cs _ hbP.1, by
      rw [← F73.RootApi.rootRefl_conj cs hbP.1]
      exact P.mul_mem (P.mul_mem hs hbP.2) (P.inv_mem hs)⟩
  by_cases hz : CoxeterMatrix.geometricForm M (simpleRoot j) b = 0
  · simpa only [sig, Glue.geometricRepresentation_simple_apply, hz, mul_zero, zero_smul, sub_zero] using hb
  · apply hC.2.2.1 (simpleRoot j) hj _ hp
    change CoxeterMatrix.geometricForm M (simpleRoot j)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) b) ≠ 0
    rw [Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
      Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
    intro he
    exact hz (by linarith)

lemma component_roots_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C) :
    F73.rootsIn cs (F73.fixer cs ((CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ C))) = C := by
  ext b
  constructor
  · intro hb
    have hbO := (F73.RootApi.rootRefl_mem_fixer_iff cs hb.1 _).mp hb.2
    have hbV : b ∈ Submodule.span ℝ C := by
      rw [← F73.RootApi.orthogonal_orthogonal cs (Submodule.span ℝ C)]
      intro v hv
      rw [F16.Glue.geometricForm_comm]
      exact hbO v hv
    have hVU : Submodule.span ℝ C ≤ (CoxeterMatrix.geometricForm M).orthogonal U := by
      apply Submodule.span_le.mpr
      intro c hc v hv
      rw [F16.Glue.geometricForm_comm]
      exact (F73.RootApi.rootRefl_mem_fixer_iff cs (hC.2.1 hc).1 U).mp (hC.2.1 hc).2 v hv
    have hbP : b ∈ F73.rootsIn cs (F73.fixer cs U) := by
      refine ⟨hb.1, (F73.RootApi.rootRefl_mem_fixer_iff cs hb.1 U).mpr ?_⟩
      intro v hv
      rw [F16.Glue.geometricForm_comm]
      exact hVU hbV v hv
    by_contra hbc
    have hz : ∀ c ∈ Submodule.span ℝ C, CoxeterMatrix.geometricForm M b c = 0 := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        rw [F16.Glue.geometricForm_comm]
        by_contra hn
        exact hbc (hC.2.2.1 c hc b hbP hn)
      | zero => exact map_zero _
      | add a c ha hc ia ic => simp only [map_add, ia, ic, add_zero]
      | smul r c hc ic => simp only [map_smul, ic, smul_zero]
    have hzero := hz b hbV
    rw [F73.RootApi.form_root_self cs hb.1] at hzero
    norm_num at hzero
  · intro hb
    exact ⟨(hC.2.1 hb).1, component_reflection_inner cs C (hC.2.1 hb).1 hb⟩

lemma innerOn_member [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (C : Set (B →₀ ℝ))
    (h : InnerOn cs χ Y I C) :
    prodOn cs χ (Finset.univ \ I) Y ∈ innerSubgroup cs (Submodule.span ℝ C) := by
  let u := prodOn cs χ (jZero cs χ Y I C) Y
  refine ⟨u⁻¹, Subgroup.inv_mem _ (jZero_product_inner cs χ Y I C), eq_on_span _ _ C ?_⟩
  intro b hb
  apply F16.Glue.geometricRepresentation_apply_injective cs u
  rw [F16.Glue.geometricRepresentation_apply_inv_apply]
  simpa only [sig, F16.Glue.geometricRepresentation_mul_apply] using h b hb

lemma image_span_mem (f : Module.End ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    {v : B →₀ ℝ} (hv : v ∈ Submodule.span ℝ C) : f v ∈ Submodule.span ℝ (f '' C) := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span ⟨v, hv, rfl⟩
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw iv iw => rw [map_add]; exact Submodule.add_mem _ iv iw
  | smul r v hv iv => rw [map_smul]; exact Submodule.smul_mem _ r iv

lemma innerSubgroup_conj [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (C : Set (B →₀ ℝ)) (x p : W) (hp : p ∈ innerSubgroup cs (Submodule.span ℝ C)) :
    x*p*x⁻¹ ∈ innerSubgroup cs (Submodule.span ℝ (sig cs x '' C)) := by
  obtain ⟨y, hy, hpy⟩ := hp
  refine ⟨x*y*x⁻¹, ?_, eq_on_span _ _ (sig cs x '' C) ?_⟩
  · apply (F73.RootApi.mem_fixer_iff cs _ _).mpr
    intro v hv
    have hvi : sig cs x⁻¹ v ∈ (CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ C) := by
      intro c hc
      have he := F16.Glue.geometricForm_geometricRepresentation cs x c (sig cs x⁻¹ v)
      rw [F16.Glue.geometricRepresentation_apply_inv_apply] at he
      rw [← he]
      exact hv _ (image_span_mem (sig cs x) C hc)
    simp only [F16.Glue.geometricRepresentation_mul_apply]
    rw [(F73.RootApi.mem_fixer_iff cs _ y).mp hy _ hvi,
      F16.Glue.geometricRepresentation_apply_inv_apply]
  · rintro _ ⟨c, hc, rfl⟩
    simp only [sig, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
    rw [hpy c (Submodule.subset_span hc)]

end Auxiliary

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem inner_restrict [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (p : W) (hp : p ∈ F73.fixer cs U) :
    ∃ y ∈ F73.fixer cs ((F16.CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ C)),
      ∀ v ∈ Submodule.span ℝ C, sig cs p v = sig cs y v := by
  classical
  let A := innerSubgroup cs (Submodule.span ℝ C)
  suffices hle : F73.fixer cs U ≤ A from hle hp
  obtain ⟨x, K, hP⟩ := (F73.fixer_conj_parabolic cs U).1
  rw [hP]
  apply Subgroup.map_le_iff_le_comap.mpr
  change Subgroup.closure (cs.simple '' K) ≤ _
  apply (Subgroup.closure_le _).2
  rintro _ ⟨k, hk, rfl⟩
  change x * cs.simple k * x⁻¹ ∈ A
  let b := sig cs x (simpleRoot k)
  have hb : b ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs x
    (F16.Glue.simpleRoot_mem_roots cs k)
  have hrefl : x * cs.simple k * x⁻¹ = rootRefl cs b := by
    rw [← F73.RootApi.rootRefl_simpleRoot cs k]
    exact F73.RootApi.rootRefl_conj cs (F16.Glue.simpleRoot_mem_roots cs k) x
  have hbP : b ∈ F73.rootsIn cs (F73.fixer cs U) := by
    refine ⟨hb, ?_⟩
    rw [hP, ← hrefl]
    exact ⟨cs.simple k, Subgroup.subset_closure ⟨k, hk, rfl⟩, rfl⟩
  rw [hrefl]
  by_cases hbc : b ∈ C
  · exact ⟨rootRefl cs b, component_reflection_inner cs C hb hbc, fun _ _ => rfl⟩
  · refine ⟨1, Subgroup.one_mem _, eq_on_span _ _ C ?_⟩
    intro c hc
    have hz : CoxeterMatrix.geometricForm M b c = 0 := by
      rw [F16.Glue.geometricForm_comm]
      by_contra hn
      exact hbc (hC.2.2.1 c hc b hbP hn)
    simp only [sig, F73.RootApi.rootRefl_apply cs hb, hz, mul_zero, zero_smul,
      sub_zero, F16.Glue.geometricRepresentation_one_apply]

theorem inner_of_restrict [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C) (hpos20 : T39_pos20)
    (y : W) (hy : y ∈ F73.fixer cs ((F16.CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ C)))
    (hty : ∀ v ∈ Submodule.span ℝ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) v = sig cs y v) :
    InnerOn cs χ Y I C := by
  classical
  let J0 := jZero cs χ Y I C
  let u := prodOn cs χ J0 Y
  have hu := jZero_product_inner cs χ Y I C
  have hpos : ∀ b ∈ C, b ∈ positiveRoots cs → sig cs (u*y) b ∈ positiveRoots cs := by
    intro b hb hbp
    have he := hpos20 B W cs χ (Finset.univ \ I) Y C J0
      (fun j => by simp only [J0, jZero_mem, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto)
      hCt (fun j hj => component_simple cs _ C hC j ((jZero_mem cs χ Y I C j).mp hj).2.2)
      b hb hbp
    simpa only [sig, F16.Glue.geometricRepresentation_mul_apply, hty b (Submodule.subset_span hb)] using he.2
  have hidentity : u*y = 1 := F73.inner_pos_preserving_trivial cs _ (u*y)
    (Subgroup.mul_mem _ hu hy) (fun b hb hbp =>
      hpos b ((component_roots_orth cs U C hC) ▸ hb) hbp)
  intro b hb
  change sig cs (u * prodOn cs χ (Finset.univ \ I) Y) b = b
  simp only [sig, F16.Glue.geometricRepresentation_mul_apply]
  rw [hty b (Submodule.subset_span hb), ← F16.Glue.geometricRepresentation_mul_apply,
    hidentity, F16.Glue.geometricRepresentation_one_apply]

theorem sat_inner (h39moved : T39_trace_moved) (h39basis : T39_canon_basis) (hN34 : T39_N34)
    (hspan26 : T39_span26) (htree26 : T39_tree26) (hdeg26 : T39_deg26) (hcancel : T39_cancel)
    (hpos20 : T39_pos20) (hfix20 : T39_fix20) (htrace38 : T39_trace38) (hcls38 : T39_cls38)
    (hmulti : MultiAFace) (h53 : T53_comp_vanish_A) (Q : CoxFactor) (w : Q.G)
    (s : Finset (AtomOf (CPFVtx Q.B))) (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (C0 : Set (Q.B →₀ ℝ)) (hC0 : SatComp Q w s fr C0) : InnerOn Q.cs Q.chi false (aNodes Q w s) C0 := by
  classical
  let I := aNodes Q w s
  let J0 := jZero Q.cs Q.chi false I C0
  have hJ0 : ∀ j, j ∈ J0 ↔ Q.chi.colour j = false ∧ j ∉ I ∧ simpleRoot j ∈ C0 :=
    jZero_mem Q.cs Q.chi false I C0
  have hfixed : ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0,
      sig Q.cs (prodOn Q.cs Q.chi J0 false * prodOn Q.cs Q.chi (Finset.univ \ I) false) b = b := by
    intro b hb
    by_contra hn
    have ht := h39moved Q.B Q.G Q.cs Q.irr Q.chi false I fr.H C0 J0 hC0.1 hJ0
      hC0.2.1 (fun b hb => h53 Q w s fr b (hC0.1.2.1 hb))
      (hmulti Q w s hs fr C0 hC0.1 hC0.2.1 J0 hJ0)
      (hN34 Q.B Q.G Q.cs Q.chi) (hspan26 Q.B Q.G Q.cs) (htree26 Q.B Q.G Q.cs)
      (hdeg26 Q.B Q.G Q.cs) (hcancel Q.B Q.G Q.cs Q.chi) (hpos20 Q.B Q.G Q.cs Q.chi)
      (hfix20 Q.B Q.G Q.cs Q.chi) htrace38 hcls38 ⟨b, hb, hn⟩
    have ht2 : trOn (sig Q.cs (prodOn Q.cs Q.chi (Finset.univ \ I) false))
        (Submodule.span ℝ C0) = 2 := hC0.2.2.2.1
    rw [ht2] at ht
    norm_num at ht
  have hspan := (h39basis Q.B Q.G Q.cs fr.H C0 hC0.1 (hspan26 Q.B Q.G Q.cs)).2.2
  intro b hb
  exact eq_on_span _ 1 _ hfixed b (hspan.symm ▸ Submodule.subset_span hb)

theorem r2Inner (h39moved : T39_trace_moved) (h39basis : T39_canon_basis) (hN34 : T39_N34)
    (hspan26 : T39_span26) (htree26 : T39_tree26) (hdeg26 : T39_deg26) (hcancel : T39_cancel)
    (hpos20 : T39_pos20) (hfix20 : T39_fix20) (htrace38 : T39_trace38) (hcls38 : T39_cls38)
    (hmulti : MultiAFace) (h53 : T53_comp_vanish_A)
    (h40tg : ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x) :
    R2Inner := by
  classical
  intro Q w s hs fr C0 hC0 s' hs' fr' x hconj hC' htC'
  have hinner := sat_inner h39moved h39basis hN34 hspan26 htree26 hdeg26 hcancel
    hpos20 hfix20 htrace38 hcls38 hmulti h53 Q w s hs fr C0 hC0
  refine ⟨hinner, ?_⟩
  let A := innerSubgroup Q.cs (Submodule.span ℝ C0)
  let C' : Set (Q.B →₀ ℝ) := sig Q.cs x '' C0
  let A' := innerSubgroup Q.cs (Submodule.span ℝ C')
  let g : Q.G := fr.g
  let t : Q.G := frameT Q w s
  let gp : Q.G := fr'.g
  let tp : Q.G := frameT (F62.qSwap Q) w s'
  let Hp : Submodule ℝ (Q.B →₀ ℝ) := fr'.H
  have htA : t ∈ A := innerOn_member Q.cs Q.chi false (aNodes Q w s) C0 hinner
  have htgA : t*g ∈ A := inner_restrict Q.cs fr.H C0 hC0.1 (t*g)
    ((F73.RootApi.mem_fixer_iff Q.cs fr.H (t*g)).mpr (h40tg Q w s hs fr))
  have hgA : g ∈ A := by
    have he := A.mul_mem (A.inv_mem htA) htgA
    simpa only [inv_mul_cancel_left] using he
  have hgpA : gp ∈ A' := by
    change fr'.g ∈ A'
    rw [hconj]
    exact innerSubgroup_conj Q.cs C0 x g hgA
  have htgpA : tp*gp ∈ A' := inner_restrict Q.cs Hp C' hC' (tp*gp)
    ((F73.RootApi.mem_fixer_iff Q.cs Hp (tp*gp)).mpr (h40tg (F62.qSwap Q) w s' hs' fr'))
  have htpA : tp ∈ A' := by
    have he := A'.mul_mem htgpA (A'.inv_mem hgpA)
    simpa only [mul_inv_cancel_right] using he
  obtain ⟨y, hy, hty⟩ := htpA
  exact inner_of_restrict (F62.qSwap Q).cs (F62.qSwap Q).chi false
    (aNodes (F62.qSwap Q) w s') Hp C' hC' htC' hpos20 y hy hty

end Theorems

end HXT101
