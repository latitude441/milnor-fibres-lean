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
public import Library.ParkingComplex.Step69.TV

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The trace on the second component is minus two

HAND PROOF. Let two frames of faces, one for each colour, have conjugate elements, let the bound for the first be attained at the component `C_0`, and
let `C' = x C_0` be a component of the second frame. Suppose that all branch nodes have the first colour and that on both components the involution of
the frame acts as the product of its reflections in simple roots of the component. The theorem `r3Bipart` says that the trace of the second involution
on the span of `C'` is `-2`. (1) Let `S` be the canonical simple roots in `C_0` and `J` the simple roots of the first involution in `C_0`; then `J ⊆
S`, and the trace is `|S| - 2 |J|`. Two different roots of `S` that are both in `J` or both outside `J` are orthogonal. The same holds for `S'`, `J'`
in `C'` (`face_setup`). (2) Some group element carries `S` to `S'` (`canon_conj`), by the simply transitive action on the positive systems of the
reflection group of the component. (3) `S'` is a connected graph, so it has only one division into two classes without edges inside a class. So the
image of `J` is `J'` or its complement, and `|J'| = |J|` or `|J'| + |J| = |S|` (`class_card`). (4) As the trace on `C_0` is `2`, the trace on `C'` is
`2` or `-2`. (5) `C'` has a branch root, and its node has the colour that is not that of the second involution; so the trace is at most `0`
(`opp_trace_le_zero`). So it is `-2`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT102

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

def T39_trace_fixed_count : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard)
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
    (htrace38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
      (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
      (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U),
      LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ)),
    trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
      ((F73.canonSimple cs (F73.fixer cs U) ∩ C ∩
          {b | sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b}).ncard : ℝ) -
        2 * (J0.card : ℝ)

def T39_fixed_bipartition : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (Y : Bool) (I : Finset B) (P : Subgroup W) (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hCP : C ⊆ F73.rootsIn cs P)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs P, b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) → ∀ j ∈ J0, b j = 0)
    (hN34 : ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0)
    (b b' : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs P) (hb' : b' ∈ F73.canonSimple cs P) (hbC : b ∈ C)
    (hbC' : b' ∈ C)
    (hdb : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b)
    (hdb' : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b' = b')
    (hne : b ≠ b') (hcls : (∃ j ∈ J0, b = simpleRoot j) ↔ (∃ j ∈ J0, b' = simpleRoot j)),
    F16.CoxeterMatrix.geometricForm M b b' = 0

def T39_trace_fixed_all : Prop :=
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
    (hno222 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (f : Fin 7 → B →₀ ℝ) (hf : Function.Injective f)
      (hfS : ∀ k, f k ∈ F73.canonSimple cs (F73.fixer cs U)),
      ¬ ((formGraph M).Adj (f 0) (f 1) ∧ (formGraph M).Adj (f 1) (f 2) ∧ (formGraph M).Adj (f 0) (f 3) ∧
        (formGraph M).Adj (f 3) (f 4) ∧ (formGraph M).Adj (f 0) (f 5) ∧ (formGraph M).Adj (f 5) (f 6)))
    (hcancel : ∀ (w : W) (J0 : Finset B) (Y : Bool) (U : Submodule ℝ (B →₀ ℝ)),
      (∀ j ∈ J0, χ.colour j = Y) → (∀ j ∈ J0, simpleRoot j ∈ U) →
      (∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U, sig cs w x ∈ U) →
      trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
        indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U)
    (hpath24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (hdeg : ∀ v, G.degree v ≤ 2),
      |(t.card : ℤ) - s.card| ≤ 1)
    (htwo24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2),
      (t.card : ℤ) - s.card ≤ 2 ∧
        ((t.card : ℤ) - s.card = 2 ↔ c ∈ s ∧ ∀ v, G.degree v = 1 → v ∈ t))
    (hcentre24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (hct : c ∈ t)
      (h222 : ∀ f : Fin 7 → V, Function.Injective f →
        ¬ (G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 0) (f 3) ∧ G.Adj (f 3) (f 4) ∧
          G.Adj (f 0) (f 5) ∧ G.Adj (f 5) (f 6))),
      (t.card : ℤ) - s.card ≤ 0)
    (hall : ∀ b ∈ C, sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b),
    trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 2 ∧
      ((∀ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
          {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b ∧
            F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 2) →
        |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1) ∧
      (∀ b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
            F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard →
        (∀ j ∈ J0, b0 ≠ simpleRoot j) →
        trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 0)

def T39_canon_basis : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard),
    (F73.canonSimple cs (F73.fixer cs U) ∩ C).Finite ∧
      LinearIndependent ℝ ((↑) : (F73.canonSimple cs (F73.fixer cs U) ∩ C : Set (B →₀ ℝ)) → B →₀ ℝ) ∧
      Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) = Submodule.span ℝ C

def T51_centre_not_J0 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
    (c0 : B) (N0 : Finset B) (hN0 : ∀ b, b ∈ N0 ↔ (coxeterGraph M).Adj c0 b) (h3 : N0.card = 3)
    (hYc : χ.colour c0 ≠ Y)
    (h21 : ∀ (c : B) (N : Finset B) (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj c b) (h3 : N.card = 3)
      (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
      (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
      (b : Fin 3 → B →₀ ℝ) (hpos : ∀ k, b k ∈ positiveRoots cs)
      (hsupp : ∀ k, ∀ i ∈ D, b k i = 0)
      (horth : ∀ k l, k ≠ l → F16.CoxeterMatrix.geometricForm M (b k) (b l) = 0)
      (hfix : ∀ k, sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) (b k) = b k)
      (hpair : ∀ k, 2 * F16.CoxeterMatrix.geometricForm M (b k) (simpleRoot j) = -1)
      (hirr : IsIrreducible M)
      (hint : ∀ β ∈ roots cs, ∀ i, ∃ z : ℤ, β i = z)
      (hconnsupp : ∀ b ∈ roots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected),
      χ.colour j = χ.colour c)
    (h25 : ∀ (J J0 : Finset B) (Y : Bool) (hJ0 : J0 ⊆ J),
      prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hall : ∀ b ∈ C, sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b)
    (b0 : B →₀ ℝ) (hb0 : b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C)
    (hb03 : 3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard),
    ∀ j ∈ J0, b0 ≠ simpleRoot j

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

def T39_no222 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W),
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (f : Fin 7 → B →₀ ℝ) (hf : Function.Injective f)
      (hfS : ∀ k, f k ∈ F73.canonSimple cs (F73.fixer cs U)),
      ¬ ((formGraph M).Adj (f 0) (f 1) ∧ (formGraph M).Adj (f 1) (f 2) ∧ (formGraph M).Adj (f 0) (f 3) ∧
        (formGraph M).Adj (f 3) (f 4) ∧ (formGraph M).Adj (f 0) (f 5) ∧ (formGraph M).Adj (f 5) (f 6))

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

def T39_trace38 : Prop :=
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
      (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
      (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U),
      LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ)

def T39_path24 : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (hdeg : ∀ v, G.degree v ≤ 2),
      |(t.card : ℤ) - s.card| ≤ 1

def T39_two24 : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2),
      (t.card : ℤ) - s.card ≤ 2 ∧
        ((t.card : ℤ) - s.card = 2 ↔ c ∈ s ∧ ∀ v, G.degree v = 1 → v ∈ t)

def T39_centre24 : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (hct : c ∈ t)
      (h222 : ∀ f : Fin 7 → V, Function.Injective f →
        ¬ (G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 0) (f 3) ∧ G.Adj (f 3) (f 4) ∧
          G.Adj (f 0) (f 5) ∧ G.Adj (f 5) (f 6))),
      (t.card : ℤ) - s.card ≤ 0

def T51_21 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ (c : B) (N : Finset B) (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj c b) (h3 : N.card = 3)
      (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
      (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
      (b : Fin 3 → B →₀ ℝ) (hpos : ∀ k, b k ∈ positiveRoots cs)
      (hsupp : ∀ k, ∀ i ∈ D, b k i = 0)
      (horth : ∀ k l, k ≠ l → F16.CoxeterMatrix.geometricForm M (b k) (b l) = 0)
      (hfix : ∀ k, sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) (b k) = b k)
      (hpair : ∀ k, 2 * F16.CoxeterMatrix.geometricForm M (b k) (simpleRoot j) = -1)
      (hirr : IsIrreducible M)
      (hint : ∀ β ∈ roots cs, ∀ i, ∃ z : ℤ, β i = z)
      (hconnsupp : ∀ b ∈ roots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected),
      χ.colour j = χ.colour c

def T51_25 : Prop :=
  ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ (J J0 : Finset B) (Y : Bool) (hJ0 : J0 ⊆ J),
      prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y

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

def BranchCol (Q : CoxFactor) (Y : Bool) : Prop :=
  ∀ c : Q.B, 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card → Q.chi.colour c = Y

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

def R3Bipart : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    ∀ C0 : Set (Q.B →₀ ℝ), SatComp Q w s fr C0 →
    ∀ s' ∈ Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi Refl.S w, ∀ fr' : FaceFrame (F62.qSwap Q) w s',
    ∀ x : Q.G, fr'.g = x * fr.g * x⁻¹ →
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr'.H) (⇑(sig Q.cs x) '' C0) →
    (∀ β ∈ ⇑(sig Q.cs x) '' C0,
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT (F62.qSwap Q) w s') β ∈ ⇑(sig Q.cs x) '' C0) →
    BranchCol Q false →
    InnerOn Q.cs Q.chi false (aNodes Q w s) C0 →
    InnerOn (F62.qSwap Q).cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0) →
      trOn (sig Q.cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ (⇑(sig Q.cs x) '' C0)) = -2

end FrameDefs

private lemma rootsIn_fixer_orth_eq {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C) :
    F73.rootsIn cs
      (F73.fixer cs (LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) (Submodule.span ℝ C))) = C := by
  set OC := LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) (Submodule.span ℝ C)
  ext b
  constructor
  · intro hb
    have hb_root : b ∈ roots cs := hb.1
    have hb_orth : ∀ y ∈ OC, F16.CoxeterMatrix.geometricForm M b y = 0 :=
      (F73.RootApi.rootRefl_mem_fixer_iff cs hb_root OC).1 hb.2
    have hb_OOC : b ∈ LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) OC := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      change F16.CoxeterMatrix.geometricForm M y b = 0
      rw [F16.Glue.geometricForm_comm]
      exact hb_orth y hy
    have hb_span : b ∈ Submodule.span ℝ C := by
      rwa [F73.RootApi.orthogonal_orthogonal cs (Submodule.span ℝ C)] at hb_OOC
    have hbU : ∀ u ∈ U, F16.CoxeterMatrix.geometricForm M b u = 0 := by
      intro u hu
      have hlin : ∀ v ∈ Submodule.span ℝ C, F16.CoxeterMatrix.geometricForm M v u = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem c hc =>
          exact ((F73.RootApi.rootRefl_mem_fixer_iff cs (hC.2.1 hc).1 U).1 (hC.2.1 hc).2) u hu
        | zero => simp
        | add x y _ _ hx hy => simp [map_add, LinearMap.add_apply, hx, hy]
        | smul r x _ hx => simp [map_smul, LinearMap.smul_apply, hx]
      exact hlin b hb_span
    have hb_inU : b ∈ F73.rootsIn cs (F73.fixer cs U) :=
      ⟨hb_root, (F73.RootApi.rootRefl_mem_fixer_iff cs hb_root U).2 hbU⟩
    have hex : ∃ c ∈ C, F16.CoxeterMatrix.geometricForm M c b ≠ 0 := by
      by_contra hall0
      have hall0' : ∀ c ∈ C, F16.CoxeterMatrix.geometricForm M c b = 0 := by
        intro c hc
        by_contra hne
        exact hall0 ⟨c, hc, hne⟩
      have hlin : ∀ v ∈ Submodule.span ℝ C, F16.CoxeterMatrix.geometricForm M v b = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem c hc => exact hall0' c hc
        | zero => simp
        | add x y _ _ hx hy => simp [map_add, LinearMap.add_apply, hx, hy]
        | smul r x _ hx => simp [map_smul, LinearMap.smul_apply, hx]
      have hbb0 : F16.CoxeterMatrix.geometricForm M b b = 0 := hlin b hb_span
      have hbb1 : F16.CoxeterMatrix.geometricForm M b b = 1 := F73.RootApi.form_root_self cs hb_root
      linarith
    obtain ⟨c, hcC, hcb⟩ := hex
    exact hC.2.2.1 c hcC b hb_inU hcb
  · intro hbC
    have hb_root : b ∈ roots cs := (hC.2.1 hbC).1
    refine ⟨hb_root, (F73.RootApi.rootRefl_mem_fixer_iff cs hb_root OC).2 ?_⟩
    intro y hy
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hy
    exact hy b (Submodule.subset_span hbC)

private lemma canonSimple_inter_eq_orth {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C) :
    F73.canonSimple cs (F73.fixer cs U) ∩ C =
      F73.canonSimple cs
        (F73.fixer cs (LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) (Submodule.span ℝ C))) := by
  set OC := LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) (Submodule.span ℝ C)
  have hroots : F73.rootsIn cs (F73.fixer cs OC) = C := rootsIn_fixer_orth_eq cs U C hC
  ext b
  constructor
  · rintro ⟨hb_can, hbC⟩
    rw [F73.RootApi.mem_canonSimple_iff] at hb_can ⊢
    rw [hroots]
    refine ⟨hbC, hb_can.2.1, ?_⟩
    rintro ⟨c, d, hc, hd, hcp, hdp, hcne, hdne, r, s, hr, hs, he⟩
    exact hb_can.2.2 ⟨c, d, hC.2.1 hc, hC.2.1 hd, hcp, hdp, hcne, hdne, r, s, hr, hs, he⟩
  · intro hb_can
    rw [F73.RootApi.mem_canonSimple_iff, hroots] at hb_can
    obtain ⟨hbC, hbpos, hbnd⟩ := hb_can
    refine ⟨?_, hbC⟩
    rw [F73.RootApi.mem_canonSimple_iff]
    refine ⟨hC.2.1 hbC, hbpos, ?_⟩
    rintro ⟨c, d, hcP, hdP, hcp, hdp, hcne, hdne, r, s, hr, hs, he⟩
    have horth_out : ∀ {e f : B →₀ ℝ}, e ∈ C → f ∈ F73.rootsIn cs (F73.fixer cs U) → f ∉ C →
        F16.CoxeterMatrix.geometricForm M e f = 0 := by
      intro e f he hf hf_not
      by_contra hne
      exact hf_not (hC.2.2.1 e he f hf hne)
    have horth_both : c ∈ C ∨ d ∈ C := by
      by_contra hnone
      have hc_not : c ∉ C := fun hc => hnone (Or.inl hc)
      have hd_not : d ∉ C := fun hd => hnone (Or.inr hd)
      have hbc : F16.CoxeterMatrix.geometricForm M b c = 0 := horth_out hbC hcP hc_not
      have hbd : F16.CoxeterMatrix.geometricForm M b d = 0 := horth_out hbC hdP hd_not
      have hbb1 : F16.CoxeterMatrix.geometricForm M b b = 1 := F73.RootApi.form_root_self cs (hC.2.1 hbC).1
      have hbb0 : F16.CoxeterMatrix.geometricForm M b b = 0 := by
        rw [congrArg (F16.CoxeterMatrix.geometricForm M b) he,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hbc, hbd]
        ring
      linarith
    have hcC : c ∈ C := by
      by_contra hc_not
      have hdC : d ∈ C := horth_both.resolve_left hc_not
      have hbc : F16.CoxeterMatrix.geometricForm M b c = 0 := horth_out hbC hcP hc_not
      have hdc : F16.CoxeterMatrix.geometricForm M d c = 0 := horth_out hdC hcP hc_not
      have hcc : F16.CoxeterMatrix.geometricForm M c c = 1 := F73.RootApi.form_root_self cs hcP.1
      rw [he] at hbc
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hcc, hdc] at hbc
      linarith
    have hdC : d ∈ C := by
      by_contra hd_not
      have hbd : F16.CoxeterMatrix.geometricForm M b d = 0 := horth_out hbC hdP hd_not
      have hcd : F16.CoxeterMatrix.geometricForm M c d = 0 := horth_out hcC hdP hd_not
      have hdd : F16.CoxeterMatrix.geometricForm M d d = 1 := F73.RootApi.form_root_self cs hdP.1
      rw [he] at hbd
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hcd, hdd] at hbd
      linarith
    exact hbnd ⟨c, d, hcC, hdC, hcp, hdp, hcne, hdne, r, s, hr, hs, he⟩

private lemma simpleRoot_injective {B : Type} : Function.Injective (simpleRoot : B → (B →₀ ℝ)) := by
  classical
  intro i j h
  by_contra hij
  have hj := congrArg (fun f : B →₀ ℝ => f j) h
  simp [simpleRoot, hij] at hj

private lemma mem_jZero_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (C : Set (B →₀ ℝ)) (j : B) :
    j ∈ jZero cs χ Y I C ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C := by
  simp [jZero]

private lemma face_setup_aux
    (h39count : T39_trace_fixed_count) (h39bip : T39_fixed_bipartition)
    (hN34 : T39_N34) (hspan26 : T39_span26) (hcancel : T39_cancel)
    (hpos20 : T39_pos20) (htrace38 : T39_trace38)
    (Q1 : CoxFactor) (I1 : Finset Q1.B) (U1 : Submodule ℝ (Q1.B →₀ ℝ))
    (C1 : Set (Q1.B →₀ ℝ))
    (hC1 : F73.IsRootComponent Q1.cs (F73.fixer Q1.cs U1) C1)
    (hC1t : ∀ β ∈ C1, F16.CoxeterSystem.geometricRepresentation Q1.cs
      (prodOn Q1.cs Q1.chi (Finset.univ \ I1) false) β ∈ C1)
    (hCI1 : ∀ b ∈ C1, ∀ i ∈ I1, b i = 0)
    (hmulti1 : ∀ b ∈ F73.canonSimple Q1.cs (F73.fixer Q1.cs U1), b ∈ C1 →
      (∀ j ∈ jZero Q1.cs Q1.chi false I1 C1, b ≠ simpleRoot j) →
      ∀ j ∈ jZero Q1.cs Q1.chi false I1 C1, b j = 0)
    (hInn1 : InnerOn Q1.cs Q1.chi false I1 C1) :
    trOn (sig Q1.cs (prodOn Q1.cs Q1.chi (Finset.univ \ I1) false)) (Submodule.span ℝ C1) =
        ((F73.canonSimple Q1.cs (F73.fixer Q1.cs U1) ∩ C1).ncard : ℝ) -
          2 * ((jZero Q1.cs Q1.chi false I1 C1).card : ℝ) ∧
      simpleRoot '' (jZero Q1.cs Q1.chi false I1 C1 : Set Q1.B) ⊆
        F73.canonSimple Q1.cs (F73.fixer Q1.cs U1) ∩ C1 ∧
      (simpleRoot '' (jZero Q1.cs Q1.chi false I1 C1 : Set Q1.B)).ncard =
        (jZero Q1.cs Q1.chi false I1 C1).card ∧
      (∀ b ∈ F73.canonSimple Q1.cs (F73.fixer Q1.cs U1) ∩ C1,
        ∀ b' ∈ F73.canonSimple Q1.cs (F73.fixer Q1.cs U1) ∩ C1, b ≠ b' →
          (b ∈ simpleRoot '' (jZero Q1.cs Q1.chi false I1 C1 : Set Q1.B) ↔
            b' ∈ simpleRoot '' (jZero Q1.cs Q1.chi false I1 C1 : Set Q1.B)) →
          F16.CoxeterMatrix.geometricForm Q1.M b b' = 0) := by
  have hJ1 : ∀ j, j ∈ jZero Q1.cs Q1.chi false I1 C1 ↔
      Q1.chi.colour j = false ∧ j ∉ I1 ∧ simpleRoot j ∈ C1 :=
    mem_jZero_iff Q1.cs Q1.chi false I1 C1
  set J1 := jZero Q1.cs Q1.chi false I1 C1
  have hcnt := h39count Q1.B Q1.G Q1.cs Q1.chi false I1 U1 C1 J1 hC1 hJ1 hC1t
    (hspan26 Q1.B Q1.G Q1.cs) (hcancel Q1.B Q1.G Q1.cs Q1.chi) (hpos20 Q1.B Q1.G Q1.cs Q1.chi) htrace38
  have hfix : (F73.canonSimple Q1.cs (F73.fixer Q1.cs U1) ∩ C1) ∩
      {b | sig Q1.cs (prodOn Q1.cs Q1.chi J1 false * prodOn Q1.cs Q1.chi (Finset.univ \ I1) false) b = b} =
      F73.canonSimple Q1.cs (F73.fixer Q1.cs U1) ∩ C1 :=
    Set.inter_eq_left.mpr fun b hb => hInn1 b hb.2
  rw [hfix] at hcnt
  refine ⟨hcnt, ?_, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    have hjC1 : simpleRoot j ∈ C1 := (hJ1 j).mp hj |>.2.2
    exact ⟨F73.simple_mem_canonSimple Q1.cs (F73.fixer Q1.cs U1) j (hC1.2.1 hjC1), hjC1⟩
  · rw [Set.ncard_image_of_injective (J1 : Set Q1.B) simpleRoot_injective, Set.ncard_coe_finset]
  · intro b hb b' hb' hne hcls
    have hmem : ∀ v : Q1.B →₀ ℝ, v ∈ simpleRoot '' (J1 : Set Q1.B) ↔ ∃ j ∈ J1, v = simpleRoot j := by
      intro v
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
    rw [hmem b, hmem b'] at hcls
    exact h39bip Q1.B Q1.G Q1.cs Q1.chi false I1 (F73.fixer Q1.cs U1) C1 J1
      hC1.2.1 hJ1 hCI1 hmulti1 (hN34 Q1.B Q1.G Q1.cs Q1.chi)
      b b' hb.1 hb'.1 hb.2 hb'.2 (hInn1 b hb.2) (hInn1 b' hb'.2) hne hcls

private lemma face_setup
    (h39count : T39_trace_fixed_count) (h39bip : T39_fixed_bipartition)
    (hN34 : T39_N34) (hspan26 : T39_span26) (hcancel : T39_cancel)
    (hpos20 : T39_pos20) (htrace38 : T39_trace38)
    (hmulti : MultiAFace) (h53 : T53_comp_vanish_A)
    (Q1 : CoxFactor) (w1 : Q1.G) (s1 : Finset (AtomOf (CPFVtx Q1.B)))
    (hs1 : s1 ∈ Kfw Q1.cs Q1.chi Refl.S w1) (fr1 : FaceFrame Q1 w1 s1)
    (C1 : Set (Q1.B →₀ ℝ))
    (hC1 : F73.IsRootComponent Q1.cs (F73.fixer Q1.cs fr1.H) C1)
    (hC1t : ∀ β ∈ C1, F16.CoxeterSystem.geometricRepresentation Q1.cs (frameT Q1 w1 s1) β ∈ C1)
    (hInn1 : InnerOn Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1) :
    trOn (sig Q1.cs (frameT Q1 w1 s1)) (Submodule.span ℝ C1) =
        ((F73.canonSimple Q1.cs (F73.fixer Q1.cs fr1.H) ∩ C1).ncard : ℝ) -
          2 * ((jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1).card : ℝ) ∧
      simpleRoot '' (jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1 : Set Q1.B) ⊆
        F73.canonSimple Q1.cs (F73.fixer Q1.cs fr1.H) ∩ C1 ∧
      (simpleRoot '' (jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1 : Set Q1.B)).ncard =
        (jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1).card ∧
      (∀ b ∈ F73.canonSimple Q1.cs (F73.fixer Q1.cs fr1.H) ∩ C1,
        ∀ b' ∈ F73.canonSimple Q1.cs (F73.fixer Q1.cs fr1.H) ∩ C1, b ≠ b' →
          (b ∈ simpleRoot '' (jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1 : Set Q1.B) ↔
            b' ∈ simpleRoot '' (jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1 : Set Q1.B)) →
          F16.CoxeterMatrix.geometricForm Q1.M b b' = 0) :=
  face_setup_aux h39count h39bip hN34 hspan26 hcancel hpos20 htrace38
    Q1 (aNodes Q1 w1 s1) fr1.H C1 hC1 hC1t
    (fun b hb i hi => h53 Q1 w1 s1 fr1 b (hC1.2.1 hb) i hi)
    (hmulti Q1 w1 s1 hs1 fr1 C1 hC1 hC1t
      (jZero Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1)
      (mem_jZero_iff Q1.cs Q1.chi false (aNodes Q1 w1 s1) C1))
    hInn1

private lemma opp_trace_le_zero
    (h39all : T39_trace_fixed_all) (h51centre : T51_centre_not_J0)
    (hN34 : T39_N34) (hspan26 : T39_span26) (htree26 : T39_tree26) (hdeg26 : T39_deg26)
    (hno222 : T39_no222) (hcancel : T39_cancel)
    (hpath24 : T39_path24) (htwo24 : T39_two24) (hcentre24 : T39_centre24)
    (h21 : T51_21) (h25 : T51_25)
    (Q : CoxFactor) (I' : Finset Q.B) (U' : Submodule ℝ (Q.B →₀ ℝ)) (C' : Set (Q.B →₀ ℝ))
    (hC' : F73.IsRootComponent Q.cs (F73.fixer Q.cs U') C')
    (hC't : ∀ β ∈ C', F16.CoxeterSystem.geometricRepresentation Q.cs
      (prodOn Q.cs (F62.qSwap Q).chi (Finset.univ \ I') false) β ∈ C')
    (hCI' : ∀ b ∈ C', ∀ i ∈ I', b i = 0)
    (hmulti' : ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U'), b ∈ C' →
      (∀ j ∈ jZero Q.cs (F62.qSwap Q).chi false I' C', b ≠ simpleRoot j) →
      ∀ j ∈ jZero Q.cs (F62.qSwap Q).chi false I' C', b j = 0)
    (hBranch : BranchCol Q false)
    (hInn' : InnerOn Q.cs (F62.qSwap Q).chi false I' C')
    (b0' : Q.B →₀ ℝ)
    (hb0'_mem : b0' ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U') ∩ C')
    (hb0'_deg : 3 ≤ {c' | c' ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U') ∩ C' ∧ c' ≠ b0' ∧
      F16.CoxeterMatrix.geometricForm Q.M b0' c' ≠ 0}.ncard) :
    trOn (sig Q.cs (prodOn Q.cs (F62.qSwap Q).chi (Finset.univ \ I') false)) (Submodule.span ℝ C') ≤ 0 := by
  have hJ0' : ∀ j, j ∈ jZero Q.cs (F62.qSwap Q).chi false I' C' ↔
      (F62.qSwap Q).chi.colour j = false ∧ j ∉ I' ∧ simpleRoot j ∈ C' :=
    mem_jZero_iff Q.cs (F62.qSwap Q).chi false I' C'
  set S' : Set (Q.B →₀ ℝ) := F73.canonSimple Q.cs (F73.fixer Q.cs U') ∩ C'
  obtain ⟨z, K, -, hcs⟩ := F73.canon_simple_conj Q.cs U'
  have hb0'_can : b0' ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U') := hb0'_mem.1
  rw [hcs] at hb0'_can
  obtain ⟨_, ⟨c0, -, rfl⟩, hb0'_eq⟩ := hb0'_can
  set N0 : Finset Q.B := Finset.univ.filter fun t => t ≠ c0 ∧ Q.M c0 t ≠ 2
  have hc0_deg : 3 ≤ N0.card := by
    set NS' := {c' | c' ∈ S' ∧ c' ≠ b0' ∧ F16.CoxeterMatrix.geometricForm Q.M b0' c' ≠ 0}
    let gz : Q.B → (Q.B →₀ ℝ) := fun t => F16.CoxeterSystem.geometricRepresentation Q.cs z (simpleRoot t)
    have hsub : NS' ⊆ gz '' (N0 : Set Q.B) := by
      rintro c' ⟨hc'S', hc'ne, hc'B⟩
      have hc'can : c' ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U') := hc'S'.1
      rw [hcs] at hc'can
      obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hc'can
      have htc0 : t ≠ c0 := by
        rintro rfl
        exact hc'ne hb0'_eq
      rw [← hb0'_eq, F16.Glue.geometricForm_geometricRepresentation Q.cs z] at hc'B
      have hM2 : Q.M c0 t ≠ 2 :=
        fun h2 => hc'B ((F73.RootApi.form_simpleRoot_eq_zero_iff c0 t htc0.symm).2 h2)
      exact ⟨t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htc0, hM2⟩), rfl⟩
    have h1 : NS'.ncard ≤ (gz '' (N0 : Set Q.B)).ncard :=
      Set.ncard_le_ncard hsub ((Set.toFinite (N0 : Set Q.B)).image gz)
    have h2 : (gz '' (N0 : Set Q.B)).ncard ≤ (N0 : Set Q.B).ncard :=
      Set.ncard_image_le (Set.toFinite (N0 : Set Q.B))
    have h3' : (N0 : Set Q.B).ncard = N0.card := Set.ncard_coe_finset N0
    exact hb0'_deg.trans (h1.trans (h3' ▸ h2))
  have h3 : N0.card = 3 := le_antisymm (F69.TV.deg_le_three Q c0) hc0_deg
  have hN0 : ∀ b, b ∈ N0 ↔ (coxeterGraph Q.M).Adj c0 b := by
    intro b
    rw [Finset.mem_filter, ← F25.Glue.coxeterGraph_eq_F16, F25.Glue.coxeterGraph_adj_iff]
    exact ⟨fun h => ⟨fun e => h.2.1 e.symm, h.2.2⟩, fun h => ⟨Finset.mem_univ _, fun e => h.1 e.symm, h.2⟩⟩
  have hall3 : ∀ u v, (coxeterGraph Q.M).Adj u v → Q.M u v = 3 := by
    intro u v hadj
    rw [← F25.Glue.coxeterGraph_eq_F16, F25.Glue.coxeterGraph_adj_iff] at hadj
    rcases F69.TV.branch_all_three Q hc0_deg u v hadj.1 with h2 | h3'
    · exact (hadj.2 h2).elim
    · exact h3'
  have hYc : (F62.qSwap Q).chi.colour c0 ≠ false := by
    have hc0_col : Q.chi.colour c0 = false := hBranch c0 hc0_deg
    change (!Q.chi.colour c0) ≠ false
    simp [hc0_col]
  have hb0'_not_J0' : ∀ j ∈ jZero Q.cs (F62.qSwap Q).chi false I' C', b0' ≠ simpleRoot j :=
    h51centre Q.B Q.G Q.cs Q.irr (F62.qSwap Q).chi false I' U' C'
      (jZero Q.cs (F62.qSwap Q).chi false I' C')
      hC' hJ0' hCI' hmulti' hall3 c0 N0 hN0 h3 hYc
      (h21 Q.B Q.G Q.cs (F62.qSwap Q).chi) (h25 Q.B Q.G Q.cs (F62.qSwap Q).chi) (htree26 Q.B Q.G Q.cs)
      hInn' b0' hb0'_mem hb0'_deg
  exact (h39all Q.B Q.G Q.cs Q.irr (F62.qSwap Q).chi false I' U' C'
    (jZero Q.cs (F62.qSwap Q).chi false I' C')
    hC' hJ0' hC't hCI' hmulti'
    (hN34 Q.B Q.G Q.cs (F62.qSwap Q).chi) (hspan26 Q.B Q.G Q.cs) (htree26 Q.B Q.G Q.cs)
    (hdeg26 Q.B Q.G Q.cs) (hno222 Q.B Q.G Q.cs) (hcancel Q.B Q.G Q.cs (F62.qSwap Q).chi)
    hpath24 htwo24 hcentre24 hInn').2.2 b0' hb0'_mem hb0'_deg hb0'_not_J0'

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem canon_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U U' : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C) (x : W)
    (hC' : F73.IsRootComponent cs (F73.fixer cs U') (⇑(sig cs x) '' C)) :
    ∃ y : W, ⇑(sig cs y) '' (F73.canonSimple cs (F73.fixer cs U) ∩ C) =
      F73.canonSimple cs (F73.fixer cs U') ∩ ⇑(sig cs x) '' C := by
  set C' : Set (B →₀ ℝ) := ⇑(sig cs x) '' C
  set OC := LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) (Submodule.span ℝ C)
  set OC' := LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) (Submodule.span ℝ C')
  have hroots : F73.rootsIn cs (F73.fixer cs OC) = C := rootsIn_fixer_orth_eq cs U C hC
  have hroots' : F73.rootsIn cs (F73.fixer cs OC') = C' := rootsIn_fixer_orth_eq cs U' C' hC'
  have hcan : F73.canonSimple cs (F73.fixer cs U) ∩ C = F73.canonSimple cs (F73.fixer cs OC) :=
    canonSimple_inter_eq_orth cs U C hC
  have hcan' : F73.canonSimple cs (F73.fixer cs U') ∩ C' = F73.canonSimple cs (F73.fixer cs OC') :=
    canonSimple_inter_eq_orth cs U' C' hC'
  obtain ⟨ρ, hρ⟩ := F73.RootApi.exists_openChamber cs
  have hy : ∀ β ∈ F16.roots cs, (∀ z ∈ (OC' : Set (B →₀ ℝ)), F16.CoxeterMatrix.geometricForm M β z = 0) →
      F16.CoxeterMatrix.geometricForm M β (F16.CoxeterSystem.geometricRepresentation cs x ρ) ≠ 0 := by
    intro β hβ _
    have e := F16.Glue.geometricForm_geometricRepresentation cs x
      (F16.CoxeterSystem.geometricRepresentation cs x⁻¹ β) ρ
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at e
    rw [e]
    exact F73.Canon.form_ne_zero_of_openChamber cs hρ (F16.Glue.geometricRepresentation_mem_roots cs x⁻¹ hβ)
  have hy' : ∀ β ∈ F16.roots cs, (∀ z ∈ (OC' : Set (B →₀ ℝ)), F16.CoxeterMatrix.geometricForm M β z = 0) →
      F16.CoxeterMatrix.geometricForm M β ρ ≠ 0 :=
    fun β hβ _ => F73.Canon.form_ne_zero_of_openChamber cs hρ hβ
  obtain ⟨g, ⟨hgO', hgs⟩, -⟩ := F70.stab_posSys_simply_transitive_set cs (OC' : Set (B →₀ ℝ))
    (F16.CoxeterSystem.geometricRepresentation cs x ρ) ρ hy hy'
  have hg_fix : g ∈ F73.fixer cs OC' := (F73.RootApi.mem_fixer_iff cs OC' g).2 hgO'
  have hstab : ∀ {h : W}, h ∈ F73.fixer cs OC' → ∀ β ∈ C', sig cs h β ∈ C' := by
    intro h hh β hβ
    rw [← hroots'] at hβ ⊢
    refine ⟨F16.Glue.geometricRepresentation_mem_roots cs h hβ.1, ?_⟩
    rw [sig, ← F73.RootApi.rootRefl_conj cs hβ.1 h]
    exact (F73.fixer cs OC').mul_mem ((F73.fixer cs OC').mul_mem hh hβ.2) ((F73.fixer cs OC').inv_mem hh)
  have hsign : ∀ c ∈ C, sig cs (g * x) c ∈ positiveRoots cs ↔ c ∈ positiveRoots cs := by
    intro c hc
    have hc_root : c ∈ roots cs := (hC.2.1 hc).1
    have hβC' : sig cs x c ∈ C' := ⟨c, hc, rfl⟩
    have hβin : sig cs x c ∈ F73.rootsIn cs (F73.fixer cs OC') := by rwa [hroots']
    have hβO' := (F73.RootApi.rootRefl_mem_fixer_iff cs hβin.1 OC').1 hβin.2
    have key := hgs (sig cs x c) hβin.1 hβO'
    change 0 < F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs x c)) ρ ↔
      0 < F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs x c)
        (F16.CoxeterSystem.geometricRepresentation cs x ρ) at key
    rw [← F16.Glue.geometricRepresentation_mul_apply cs g x c,
      F16.Glue.geometricForm_geometricRepresentation cs x c ρ] at key
    rw [sig, F73.RootApi.mem_positiveRoots_iff_form_pos cs hρ
        (F16.Glue.geometricRepresentation_mem_roots cs (g * x) hc_root),
      F73.RootApi.mem_positiveRoots_iff_form_pos cs hρ hc_root]
    exact key
  have htrans : F73.canonSimple cs (F73.fixer cs OC') =
      ⇑(sig cs (g * x)) '' F73.canonSimple cs (F73.fixer cs OC) := by
    apply F73.Canon.canonSimple_transport cs (F73.fixer cs OC) (F73.fixer cs OC')
      (sig cs (g * x)) (F16.Glue.geometricRepresentation_apply_injective cs (g * x))
    · intro c hc hcp
      rw [hroots] at hc
      rw [hroots']
      refine ⟨?_, (hsign c hc).2 hcp⟩
      change F16.CoxeterSystem.geometricRepresentation cs (g * x) c ∈ C'
      rw [F16.Glue.geometricRepresentation_mul_apply cs g x c]
      exact hstab hg_fix (sig cs x c) ⟨c, hc, rfl⟩
    · intro b hb hbp
      rw [hroots'] at hb
      obtain ⟨c, hcC, hcx⟩ := hstab ((F73.fixer cs OC').inv_mem hg_fix) b hb
      have hfc : sig cs (g * x) c = b := by
        change F16.CoxeterSystem.geometricRepresentation cs (g * x) c = b
        rw [F16.Glue.geometricRepresentation_mul_apply cs g x c]
        change F16.CoxeterSystem.geometricRepresentation cs g (sig cs x c) = b
        rw [hcx]
        exact F16.Glue.geometricRepresentation_apply_inv_apply cs g b
      rw [hroots]
      exact ⟨c, hcC, (hsign c hcC).1 (by rwa [hfc]), hfc⟩
  exact ⟨g * x, by rw [hcan, hcan', htrans]⟩

theorem class_card [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (S S' : Set (B →₀ ℝ)) (y : W)
    (hy : ⇑(sig cs y) '' S = S') (hS : S.Finite) (hconn : ((formGraph M).induce S').Connected)
    (A A' : Set (B →₀ ℝ)) (hA : A ⊆ S) (hA' : A' ⊆ S')
    (hAS : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → (b ∈ A ↔ b' ∈ A) → F16.CoxeterMatrix.geometricForm M b b' = 0)
    (hAS' : ∀ b ∈ S', ∀ b' ∈ S', b ≠ b' → (b ∈ A' ↔ b' ∈ A') → F16.CoxeterMatrix.geometricForm M b b' = 0) :
    A'.ncard = A.ncard ∨ A'.ncard + A.ncard = S.ncard := by
  set f : (B →₀ ℝ) → (B →₀ ℝ) := ⇑(sig cs y)
  have hf_inj : Function.Injective f := F16.Glue.geometricRepresentation_apply_injective cs y
  set B' : Set (B →₀ ℝ) := f '' A
  have hB' : B' ⊆ S' := by
    rw [← hy]
    exact Set.image_mono hA
  have hS'_fin : S'.Finite := by
    rw [← hy]
    exact hS.image f
  have hBS' : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → (u ∈ B' ↔ v ∈ B') → F16.CoxeterMatrix.geometricForm M u v = 0 := by
    intro u hu v hv huv heqv
    rw [← hy] at hu hv
    obtain ⟨b, hbS, rfl⟩ := hu
    obtain ⟨b', hb'S, rfl⟩ := hv
    have hbne : b ≠ b' := fun h => huv (congrArg f h)
    have hmem : ∀ z, f z ∈ B' ↔ z ∈ A := fun z =>
      ⟨fun ⟨a, ha, hfa⟩ => hf_inj hfa ▸ ha, fun hz => ⟨z, hz, rfl⟩⟩
    rw [hmem b, hmem b'] at heqv
    change F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs y b)
      (F16.CoxeterSystem.geometricRepresentation cs y b') = 0
    rw [F16.Glue.geometricForm_geometricRepresentation cs y b b']
    exact hAS b hbS b' hb'S hbne heqv
  let G' := (formGraph M).induce S'
  have hstep : ∀ {u v : ↥S'}, G'.Adj u v → ((u.1 ∈ A' ↔ u.1 ∈ B') ↔ (v.1 ∈ A' ↔ v.1 ∈ B')) := by
    intro u v hadj
    change (formGraph M).Adj u.1 v.1 at hadj
    rw [formGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, hform⟩ := hadj
    have hform' : F16.CoxeterMatrix.geometricForm M u.1 v.1 ≠ 0 := by
      rcases hform with h | h
      · exact h
      · rwa [F16.Glue.geometricForm_comm]
    have hnA' : ¬ (u.1 ∈ A' ↔ v.1 ∈ A') := fun h => hform' (hAS' u.1 u.2 v.1 v.2 hne h)
    have hnB' : ¬ (u.1 ∈ B' ↔ v.1 ∈ B') := fun h => hform' (hBS' u.1 u.2 v.1 v.2 hne h)
    tauto
  have hwalk : ∀ {u v : ↥S'}, G'.Walk u v → ((u.1 ∈ A' ↔ u.1 ∈ B') ↔ (v.1 ∈ A' ↔ v.1 ∈ B')) := by
    intro u v p
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  obtain ⟨u0⟩ := hconn.nonempty
  have hall : ∀ u : ↥S', (u.1 ∈ A' ↔ u.1 ∈ B') ↔ (u0.1 ∈ A' ↔ u0.1 ∈ B') := by
    intro u
    obtain ⟨p⟩ := hconn.preconnected u u0
    exact hwalk p
  have hB'_card : B'.ncard = A.ncard := Set.ncard_image_of_injective A hf_inj
  have hS'_card : S'.ncard = S.ncard := by
    rw [← hy]
    exact Set.ncard_image_of_injective S hf_inj
  rcases Classical.em (u0.1 ∈ A' ↔ u0.1 ∈ B') with h0 | h0
  · left
    have hAB : A' = B' := by
      ext z
      constructor
      · intro hz
        exact ((hall ⟨z, hA' hz⟩).2 h0).1 hz
      · intro hz
        exact ((hall ⟨z, hB' hz⟩).2 h0).2 hz
    rw [hAB, hB'_card]
  · right
    have hAB : A' = S' \ B' := by
      ext z
      constructor
      · intro hz
        have hnot : ¬ (z ∈ A' ↔ z ∈ B') := fun h => h0 ((hall ⟨z, hA' hz⟩).1 h)
        exact ⟨hA' hz, fun hzB => hnot ⟨fun _ => hzB, fun _ => hz⟩⟩
      · rintro ⟨hzS', hzB'⟩
        have hnot : ¬ (z ∈ A' ↔ z ∈ B') := fun h => h0 ((hall ⟨z, hzS'⟩).1 h)
        by_contra hzA'
        exact hnot ⟨fun h => (hzA' h).elim, fun h => (hzB' h).elim⟩
    classical
    have hB'_fin : B'.Finite := hS'_fin.subset hB'
    have hD_fin : (S' \ B').Finite := hS'_fin.subset Set.sdiff_subset
    have hunion : hD_fin.toFinset ∪ hB'_fin.toFinset = hS'_fin.toFinset := by
      ext w
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_sdiff]
      exact ⟨fun h => h.elim And.left (fun hb => hB' hb),
        fun hs => (Classical.em (w ∈ B')).elim Or.inr (fun hnb => Or.inl ⟨hs, hnb⟩)⟩
    have hdisj : Disjoint hD_fin.toFinset hB'_fin.toFinset :=
      Finset.disjoint_left.mpr fun w hw1 hw2 =>
        ((Set.Finite.mem_toFinset hD_fin).mp hw1).2 ((Set.Finite.mem_toFinset hB'_fin).mp hw2)
    have c1 : (S' \ B').ncard = hD_fin.toFinset.card := by
      conv_lhs => rw [← hD_fin.coe_toFinset]
      exact Set.ncard_coe_finset _
    have c2 : B'.ncard = hB'_fin.toFinset.card := by
      conv_lhs => rw [← hB'_fin.coe_toFinset]
      exact Set.ncard_coe_finset _
    have c3 : S'.ncard = hS'_fin.toFinset.card := by
      conv_lhs => rw [← hS'_fin.coe_toFinset]
      exact Set.ncard_coe_finset _
    have hsum : (S' \ B').ncard + B'.ncard = S'.ncard := by
      rw [c1, c2, c3, ← hunion, Finset.card_union_of_disjoint hdisj]
    rw [hAB, ← hB'_card, hsum, hS'_card]

theorem r3Bipart (h39count : T39_trace_fixed_count) (h39bip : T39_fixed_bipartition)
    (h39all : T39_trace_fixed_all) (h39basis : T39_canon_basis) (h51centre : T51_centre_not_J0)
    (hN34 : T39_N34) (hspan26 : T39_span26) (htree26 : T39_tree26) (hdeg26 : T39_deg26)
    (hno222 : T39_no222) (hcancel : T39_cancel) (hpos20 : T39_pos20) (htrace38 : T39_trace38)
    (hpath24 : T39_path24) (htwo24 : T39_two24) (hcentre24 : T39_centre24) (h21 : T51_21) (h25 : T51_25)
    (hmulti : MultiAFace) (h53 : T53_comp_vanish_A) :
    R3Bipart := by
  intro Q w s hs fr C0 hSat s' hs' fr' x _ hC' hC't hBranch hInn0 hInn'
  obtain ⟨hC0, hC0t, ⟨b0, hb0_mem, hb0_deg⟩, htr0, -, -, -⟩ := hSat
  obtain ⟨hcnt0, hA, hA_card, hAS⟩ :=
    face_setup h39count h39bip hN34 hspan26 hcancel hpos20 htrace38 hmulti h53
      Q w s hs fr C0 hC0 hC0t hInn0
  obtain ⟨hcnt', hA', hA'_card, hAS'⟩ :=
    face_setup h39count h39bip hN34 hspan26 hcancel hpos20 htrace38 hmulti h53
      (F62.qSwap Q) w s' hs' fr' (⇑(sig Q.cs x) '' C0) hC' hC't hInn'
  rw [htr0] at hcnt0
  obtain ⟨y, hyS⟩ := canon_conj Q.cs fr.H fr'.H C0 hC0 x hC'
  have hS_fin : (F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).Finite :=
    (h39basis Q.B Q.G Q.cs fr.H C0 hC0 (hspan26 Q.B Q.G Q.cs)).1
  have hy_inj : Function.Injective ⇑(sig Q.cs y) := F16.Glue.geometricRepresentation_apply_injective Q.cs y
  have hS'_ncard :
      (F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ ⇑(sig Q.cs x) '' C0).ncard =
        (F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).ncard := by
    rw [← hyS]
    exact Set.ncard_image_of_injective _ hy_inj
  have hconn :
      ((formGraph Q.M).induce (F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ ⇑(sig Q.cs x) '' C0)).Connected :=
    (htree26 Q.B Q.G Q.cs fr'.H (⇑(sig Q.cs x) '' C0) hC').connected
  have hcards := class_card Q.cs
    (F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0)
    (F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ ⇑(sig Q.cs x) '' C0)
    y hyS hS_fin hconn
    (simpleRoot '' (jZero Q.cs Q.chi false (aNodes Q w s) C0 : Set Q.B))
    (simpleRoot '' (jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0) : Set Q.B))
    hA hA' hAS hAS'
  change (simpleRoot '' (jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s')
        (⇑(sig Q.cs x) '' C0) : Set Q.B)).ncard =
      (jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0)).card at hA'_card
  rw [hA_card, hA'_card] at hcards
  change trOn (sig Q.cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ (⇑(sig Q.cs x) '' C0)) =
      ((F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ ⇑(sig Q.cs x) '' C0).ncard : ℝ) -
        2 * ((jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0)).card : ℝ) at hcnt'
  have htr'_pm :
      trOn (sig Q.cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ (⇑(sig Q.cs x) '' C0)) = 2 ∨
        trOn (sig Q.cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ (⇑(sig Q.cs x) '' C0)) = -2 := by
    rcases hcards with heq | hsum
    · left
      rw [hcnt', hS'_ncard, heq]
      exact hcnt0.symm
    · right
      have hsumR :
          ((jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0)).card : ℝ) +
            ((jZero Q.cs Q.chi false (aNodes Q w s) C0).card : ℝ) =
          ((F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).ncard : ℝ) := by exact_mod_cast hsum
      have hk :
          ((jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0)).card : ℝ) =
            ((F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).ncard : ℝ) -
              ((jZero Q.cs Q.chi false (aNodes Q w s) C0).card : ℝ) :=
        eq_sub_of_add_eq hsumR
      rw [hcnt', hS'_ncard, hk]
      have hneg :
          ((F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).ncard : ℝ) -
              2 * (((F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).ncard : ℝ) -
                ((jZero Q.cs Q.chi false (aNodes Q w s) C0).card : ℝ)) =
            -(((F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0).ncard : ℝ) -
              2 * ((jZero Q.cs Q.chi false (aNodes Q w s) C0).card : ℝ)) := by ring
      rw [hneg, ← hcnt0]
  set C' : Set (Q.B →₀ ℝ) := ⇑(sig Q.cs x) '' C0
  set S' : Set (Q.B →₀ ℝ) := F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ C'
  set b0' : Q.B →₀ ℝ := sig Q.cs y b0
  have hb0'_mem : b0' ∈ S' := by
    rw [← hyS]
    exact ⟨b0, hb0_mem, rfl⟩
  have hS'_fin : S'.Finite := by
    rw [← hyS]
    exact hS_fin.image _
  have hb0'_deg : 3 ≤ {c' | c' ∈ S' ∧ c' ≠ b0' ∧ F16.CoxeterMatrix.geometricForm Q.M b0' c' ≠ 0}.ncard := by
    set NS := {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0 ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}
    set NS' := {c' | c' ∈ S' ∧ c' ≠ b0' ∧ F16.CoxeterMatrix.geometricForm Q.M b0' c' ≠ 0}
    have hNS'_fin : NS'.Finite := hS'_fin.subset fun _ h => h.1
    have hsub : ⇑(sig Q.cs y) '' NS ⊆ NS' := by
      rintro _ ⟨c, ⟨hcS, hcne, hcB⟩, rfl⟩
      refine ⟨by rw [← hyS]; exact ⟨c, hcS, rfl⟩, fun h => hcne (hy_inj h), ?_⟩
      change F16.CoxeterMatrix.geometricForm Q.M
        (F16.CoxeterSystem.geometricRepresentation Q.cs y b0)
        (F16.CoxeterSystem.geometricRepresentation Q.cs y c) ≠ 0
      rwa [F16.Glue.geometricForm_geometricRepresentation Q.cs y b0 c]
    have himg : (⇑(sig Q.cs y) '' NS).ncard = NS.ncard := Set.ncard_image_of_injective NS hy_inj
    exact hb0_deg.trans (himg ▸ Set.ncard_le_ncard hsub hNS'_fin)
  have htr'_le : trOn (sig Q.cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ C') ≤ 0 :=
    opp_trace_le_zero h39all h51centre hN34 hspan26 htree26 hdeg26 hno222 hcancel
      hpath24 htwo24 hcentre24 h21 h25
      Q (aNodes (F62.qSwap Q) w s') fr'.H C' hC' hC't
      (fun b hb i hi => h53 (F62.qSwap Q) w s' fr' b (hC'.2.1 hb) i hi)
      (hmulti (F62.qSwap Q) w s' hs' fr' C' hC' hC't
        (jZero Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') C')
        (mem_jZero_iff Q.cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') C'))
      hBranch hInn' b0' hb0'_mem hb0'_deg
  rcases htr'_pm with hp2 | hm2
  · have hbad : (2 : ℝ) ≤ 0 := by rwa [hp2] at htr'_le
    norm_num at hbad
  · exact hm2

end Theorems

end HXT102
