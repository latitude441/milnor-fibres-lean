/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.Homology.Curved.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Abelian
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Biproduct
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.ClosedCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cokernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Basic
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangle
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.DGCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Frobenius
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Graded
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.HomComplex
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Homotopy
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Kernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Shift
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Stable
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Suspension
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Triangulated
import all Library.ThirdParty.Algebra.Homology.DG.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Basic
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Complex
import all Library.ThirdParty.Algebra.Homology.Ginzburg.Basic
import all Library.ThirdParty.Algebra.Homology.Ginzburg.ThreeDimensional
import all Library.ThirdParty.Algebra.Homology.Monoidal.Summand
import all Library.ThirdParty.Algebra.Homology.Monoidal.Tensor.Differential
import all Library.ThirdParty.Algebra.Homology.SquareZero
import all Library.ThirdParty.RepresentationTheory.Quiver.FirstArrow
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Cyclic.Derivative
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Derivation
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Grading
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Map
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.TrivialCoeff
import all Library.ThirdParty.RepresentationTheory.Quiver.Preprojective.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.Symmetrify
public import Library.MilnorTools.DoubleMulMem
public import Library.MilnorTools.ValZeroInv
public import Library.MilnorTools.IsIsoOfNe
public import Library.MilnorTools.IsoOfBij
public import Library.MilnorTools.BjZeroSrc
public import Library.MilnorTools.GDfFaithful
public import Library.MilnorTools.ClosedHomSum
public import Library.MilnorTools.KapDArrow
public import Library.MilnorTools.NoLoop
public import Library.MilnorTools.TwistOf

@[expose] public section

/-!
# Spherical twists for the Ginzburg algebra of dimension `N`

HAND PROOF. Let `N ≥ 3`, let `Γ` be the `N`-graded Ginzburg algebra of a finite quiver, and let `i` be a node without a loop. Let `P_j = e_j Γ`, let `J` be the kernel of the coefficient of the trivial path at `i`, let `I_i = P_i ∩ J`, and let `S_i` be the cone of `I_i → P_i`. Let `G` be the functor `M ↦ M J`, and `D` the finite part of the homotopy category.
(1) `step2`: `G P_j = P_j` for `j ≠ i`, and `G P_i = I_i`. (2) `key`: `G` is bijective on the maps from `P_j` to `S_k[n]`. An element of `M J` is a unique sum over the arrows that start at `i` (`star_alg`), and `d t_i = Σ ± s* s` for the loop `t_i` (`d_tl`). Compare the coefficients to find the element `m` of a map `w ↦ m w` on `I_i`; here "no loop at `i`" is used.
(3) The `S_k` generate `D`, and the `P_k` give the `S_k` by adding one arrow at a time. So `G` keeps `D` (`stab`) and is fully faithful on `D` (`ffd`), by induction over triangles from (2). (4) `gsd`: the maps `φ(w, u) = (± t_i w - (d t_i) u, t_i u)` and `ψ` (the coefficient at `t_i`) satisfy `ψ φ = 1`, and `1 - φ ψ` is the boundary of `(w, u) ↦ (u - t_i κ(u), 0)`. So `G S_i ≅ S_i[N-1]`.
(5) The cone of `M J → M` has cohomology at the node `i` only, so it is built from `S_i` by triangles. With (4) `G` is essentially surjective on `D`. Let `Φ` be its quasi-inverse. (6) `β(x) : (w, u) ↦ x w + dx · u` gives the maps from `S_i` to `M J`; it is onto up to homotopy, with kernel `M J + dM` (`unitProof_BASIS`). A finite homogeneous basis of these maps gives an isomorphism from a sum of shifts of `S_i` to the cone. So `Φ` satisfies the triangle of the spherical twist in `S_i` (`tw_So`).
(7) Each simple object at `i` is isomorphic to `S_i`, so it has a twist (`k8a`), and two twists agree on each object (`k8b`). (8) `k7`: a twist in an `N`-spherical object with perfect pairing is an equivalence: it sends `S` to `S[1-N]`, dimensions of the groups of maps are compared, and the third object of the triangle is in the image. (9) `twcl`: the triangle gives `Φ S ≅ S[1-N]` and `[Φ E] = [E] - χ(S, E)[S]`, as the class of a sum of shifts is the alternating sum.
`unitProof_TWISTN` collects (4), (7) and (9). For (7) and (9) the quiver has no oriented cycle.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace TWISTN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.PathAlgebra VIII10C.DG VIII10C.CatStab SMCD DN HEARTN

universe v u

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- `S` is `N`-spherical: `Hom(S, S[m])` has the dimension 1 for `m = 0` and `m = N`, and 0 for the other `m`. -/
def Sph (N : ℤ) (S : C) : Prop := ∀ m : ℤ, Module.finrank ℂ (S ⟶ S⟦m⟧) = if m = 0 ∨ m = N then 1 else 0

/-- the pairing `Hom(S, E) × Hom(E, S[N]) → Hom(S, S[N])` is not degenerate on the two sides, for each `E` -/
def Perf (N : ℤ) (S : C) : Prop := ∀ E : C, (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦N⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦N⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

end Cat

section Statement

variable (N : ℤ) (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- the class of the objects of `D_N` in the homotopy category: K-projective, with finite-dimensional total cohomology -/
abbrev inDN : ObjectProperty (Ho (gamN B N)) := FinCoh (gamN B N) ⊓ KProj (gamN B N)

/-- **`G S = S[N-1]`** at a node `i` without a loop. `J` is the kernel of the coefficient of the trivial path at `i`, a dg ideal `I`; `G = TWIST.GF` is the functor `M ↦ M J` of the homotopy category.
For each simple object `S` of `D_N` at `i`: `G S` is in `D_N`, `G S ≅ S[N-1]`, and `S ≅ G E'` for some `E'` in `D_N`. -/
def GSN : Prop := ∀ i : B, IsEmpty (i ⟶ i) → ∃ I : TWIST.DGI (gradeBy ℂ (degN (Q := B) N)) (dGN B N), (∀ a, a ∈ I.J ↔ trivialCoeff ℂ (GinzburgQuiver B) a i = 0) ∧
  ∀ S : DQN B N, IsSimpleAtN N i S → inDN N B ((TWIST.GF (gamN B N) I).obj S.obj) ∧ Nonempty ((TWIST.GF (gamN B N) I).obj S.obj ≅ S.obj⟦N - 1⟧) ∧
    ∃ E' : DQN B N, Nonempty ((TWIST.GF (gamN B N) I).obj E'.obj ≅ S.obj)

/-- **K8 (a) for `N`**: each simple object has a spherical twist (`VIII10C.CatStab.IsTwist`) -/
def K8a : Prop := ∀ (i : B) (S : DQN B N), IsSimpleAtN N i S → ∃ Φ : DQN B N ⥤ DQN B N, IsTwist S Φ

/-- **K8 (b) for `N`**: two twists in simple objects at one node agree on each object -/
def K8b : Prop := ∀ (i : B) (S S' : DQN B N) (Φ Φ' : DQN B N ⥤ DQN B N), IsSimpleAtN N i S → IsSimpleAtN N i S' → IsTwist S Φ → IsTwist S' Φ' → ∀ E, Nonempty (Φ.obj E ≅ Φ'.obj E)

/-- **the twist on its own object, and on the classes**: `Φ S ≅ S[1-N]`, and `[Φ E] = [E] - χ(S,E) [S]` -/
def TWCL : Prop := ∀ (i : B) (S : DQN B N) (Φ : DQN B N ⥤ DQN B N), IsSimpleAtN N i S → IsTwist S Φ → Nonempty (Φ.obj S ≅ S⟦1 - N⟧) ∧ ∀ E, cls (Φ.obj E) = cls E - DICT.chi S E • cls S

end Statement

def UNIT_TWISTN : Prop := ∀ N : ℤ, 3 ≤ N → ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)],
  GSN N B ∧ (NoCirc B → K8a N B ∧ K8b N B ∧ TWCL N B)

end TWISTN

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the two-sided dg ideal `J = ker ε_i` of `Γ` -/
noncomputable def JI (i : Q) : DGI (Gr Q) (dG Q) where
  J := LinearMap.ker (eps i).toLinearMap
  left a x hx := by
    have h1 : eps i x = 0 := hx
    show eps i (a * x) = 0
    rw [map_mul, h1, mul_zero]
  right a x hx := by
    have h1 : eps i x = 0 := hx
    show eps i (x * a) = 0
    rw [map_mul, h1, zero_mul]
  hom p x hx := eps_dec i p hx
  dm x hx := eps_d i x

theorem mem_JI (i : Q) (a : Gm Q) : a ∈ (JI i).J ↔ eps i a = 0 := Iff.rfl

/-- the inverse twist at the node `i` on the homotopy category: `M ↦ M J` -/
noncomputable abbrev GI (i : Q) : Ho (gam Q) ⥤ Ho (gam Q) := GF (gam Q) (JI i)

/-- the elements of step 9: `x` of degree -1 with `x e_i = x` and `dx ∈ M J` -/
def BX (i : Q) (M : Mdl (gam Q)) (x : M) : Prop := x ∈ M.grading (-1) ∧ op (ei i) • x = x ∧ M.differential x ∈ UJ (JI i) M

/-- the map `β(x) : S_i → M J`, `(w, u) ↦ x w + dx u`, as a statement on the values -/
def IsBet (i : Q) (M : Mdl (gam Q)) (x : M) (g : Cl (Sm i) (GM (JI i) M)) : Prop :=
  ∀ (w : Im i) (u : Pm i), (closedHom g ((w, u) : Im i × Pm i)).1 = op w.1 • x + op u.1 • M.differential x

/-- step 9 (a): `β` is onto, up to homotopy -/
def BetOnto (i : Q) (M : Mdl (gam Q)) : Prop := ∀ g : Hof (Sm i) ⟶ Hof (GM (JI i) M), ∃ (x : M) (b : Cl (Sm i) (GM (JI i) M)), BX i M x ∧ IsBet i M x b ∧ Hm b = g

/-- step 9 (a): `β(x)` exists, and it is homotopic to 0 if and only if `x ∈ M J + dM` -/
def BetKer (i : Q) (M : Mdl (gam Q)) : Prop := ∀ x : M, BX i M x → ∃ b : Cl (Sm i) (GM (JI i) M), IsBet i M x b ∧ (Hm b = 0 ↔ ∃ a ∈ UJ (JI i) M, ∃ y, x = a + M.differential y)

/-- the functor `M ↦ M J` is bijective on the maps `P_j → F[n]`, for all `n` -/
def FFP (i j : Q) (F : Ho (gam Q)) : Prop := ∀ n : ℤ, Function.Bijective fun f : Hof (Pm j) ⟶ F⟦n⟧ => (GI i).map f

/-- KEY (steps 2, 3, 4) -/
def KEYS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ j k : Q, FFP i j (Hof (Sm k))

/-- step 9 (a), from the bijectivity on `P_i` -/
def BASIS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ M : Mdl (gam Q), FFP i i (Hof M) → BetOnto i M ∧ BetKer i M

/-- generation from the `S_k` (GEN, step 5) -/
def GENS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ P : ObjectProperty (Ho (gam Q)), P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ k, P (Hof (Sm k))) → ∀ E : DQ Q, P E.obj

/-- a triangulated class with all `P_k` has all `S_k` (CELL, step 5) -/
def CELLS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ P : ObjectProperty (Ho (gam Q)), P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ k, P (Hof (Pm k))) → ∀ k, P (Hof (Sm k))

/-- step 6: `G` keeps `D` -/
def STAB (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ E : DQ Q, (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj E.obj)

/-- step 7: `G` is fully faithful on `D` -/
def FFD (i : Q) : Prop := ∀ E F : DQ Q, Function.Bijective fun f : E.obj ⟶ F.obj => (GI i).map f

/-- step 8: `G` is essentially surjective on `D`, if it is fully faithful there -/
def ESS (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → FFD i → ∀ E : DQ Q, ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ E.obj)

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Inv

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 6 at the node `i`: `G` keeps `D` -/
def StabAt (i : Q) : Prop := ∀ E : DQ Q, (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj E.obj)

/-- step 8 at the node `i`: `G` is essentially surjective on `D` -/
def EssAt (i : Q) : Prop := ∀ E : DQ Q, ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ E.obj)

/-- the inverse twist on `D` -/
noncomputable def GD (i : Q) (hS : StabAt i) : DQ Q ⥤ DQ Q := (FinCoh (gam Q) ⊓ KProj (gam Q)).lift ((FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) hS

instance (i : Q) (hS : StabAt i) : (GD i hS).Additive where
  map_add {E F f g} := ObjectProperty.hom_ext _ ((GI i).map_add (f := f.hom) (g := g.hom))

instance (i : Q) (hS : StabAt i) : (GD i hS).Linear ℂ where
  map_smul f r := ObjectProperty.hom_ext _ (Functor.map_smul (GI i) r f.hom)

noncomputable instance (i : Q) (hS : StabAt i) : (GD i hS).CommShift ℤ :=
  ObjectProperty.commShiftLift (P := FinCoh (gam Q) ⊓ KProj (gam Q)) (F := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) (hF := hS) (A := ℤ)

instance (i : Q) (hS : StabAt i) : (GD i hS).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (P := FinCoh (gam Q) ⊓ KProj (gam Q)) (F := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) (hF := hS)

theorem GD_equiv (i : Q) (hS : StabAt i) (hF : FFD i) (hE : EssAt i) : (GD i hS).IsEquivalence where
  faithful := ⟨fun {E F f g} e => ObjectProperty.hom_ext _ ((hF E F).1 (congrArg (fun t => t.hom) e))⟩
  full := ⟨fun {E F} g => by
    obtain ⟨f, hf⟩ := (hF E F).2 g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun E => by
    obtain ⟨E', ⟨e⟩⟩ := hE E
    exact ⟨E', ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end Inv

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the loop `t_i` of degree `1 - N` -/
noncomputable abbrev tl (i : Q) : Gm Q := ofArrow (GinzburgHom.loop i)

/-- the double arrow `s : j → k` (an arrow of `Q` or a dual arrow) -/
noncomputable abbrev db {j k : Q} (s : (j ⟶ k) ⊕ (k ⟶ j)) : Gm Q := ofArrow (GinzburgHom.double s)

def Star (i : Q) (F : Mdl (gam Q)) : Prop :=
  ∀ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s = 0 → op (ei i) • m = 0 ∧ ∀ k s, op (ei k) • n k s = 0

/-- the functor `G = (- · J)` is bijective on the maps from `P_j` to `F` in the homotopy category -/
def KeyAt (i j : Q) (F : Mdl (gam Q)) : Prop := Function.Bijective fun f : Hof (Pm j) ⟶ Hof F => (GI i).map f

variable (Q) in
/-- **STEP 2.** `G P_j = P_j` for `j ≠ i` and `G P_i = I_i`, as submodules of `P_j`; so `G P_j` is K-projective for each `j`. -/
def STEP2 : Prop := ∀ i : Q,
  (∀ j, j ≠ i → ∃ e : Hof (GM (JI i) (Pm j)) ≅ Hof (Pm j), e.hom = Hm (Gi (JI i) (Pm j))) ∧
  (∃ e : Hof (GM (JI i) (Pm i)) ≅ Hof (Im i), e.hom ≫ Hm (incl i) = Hm (Gi (JI i) (Pm i))) ∧
  ∀ j, KProj (gam Q) (Hof (GM (JI i) (Pm j)))

variable (Q) in
/-- **STEP 4.** (*) holds for `P_k`, `I_k`, `S_k`, and it goes to the shifts. -/
def STEP4 : Prop := ∀ i k : Q, Star i (Pm k) ∧ Star i (Im k) ∧ Star i (Sm k) ∧ ∀ (F : Mdl (gam Q)) (n : ℤ), Star i F → Star i (F.shift n)

variable (Q) in
/-- **STEP 3 (KEY).** No loop at `i`: for each `F` with (*) and each `j` the map `Hom(P_j, F) → Hom(G P_j, G F)` is bijective. -/
def KEY : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → ∀ F : Mdl (gam Q), Star i F → ∀ j, KeyAt i j F

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the sign of the double arrow `s` that starts at `i` in `d t_i` -/
def sg {i k : Q} : (i ⟶ k) ⊕ (k ⟶ i) → ℂ
  | .inl _ => -1
  | .inr _ => 1

theorem sg_sq {i k : Q} : ∀ s : (i ⟶ k) ⊕ (k ⟶ i), sg s * sg s = 1
  | .inl _ => by simp [sg]
  | .inr _ => by simp [sg]

/-- the degree of a double arrow -/
def dgs {i k : Q} : (i ⟶ k) ⊕ (k ⟶ i) → ℤ
  | .inl _ => 0
  | .inr _ => 2 - NN

theorem deg_db {i k : Q} : ∀ s : (i ⟶ k) ⊕ (k ⟶ i), dgN (Q := Q) (GinzburgHom.double s) = dgs s
  | .inl a => dgN_inl a
  | .inr a => dgN_inr a

theorem dgs_swap {i k : Q} : ∀ s : (i ⟶ k) ⊕ (k ⟶ i), dgs s.swap + dgs s = 2 - NN
  | .inl _ => by simp [dgs]
  | .inr _ => by simp [dgs]

theorem db_mem {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : db s ∈ Gr Q (dgs s) := by
  have := ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) (GinzburgHom.double s)
  rwa [deg_db s] at this

theorem db_r {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : db s * ei i = db s := arrow_r (Q := Q) (GinzburgHom.double s)

theorem db_l {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : ei k * db s = db s := arrow_l (Q := Q) k (GinzburgHom.double s) rfl

theorem tl_r (i : Q) : tl i * ei i = tl i := arrow_r (Q := Q) (GinzburgHom.loop i)

theorem tl_l (i : Q) : ei i * tl i = tl i := arrow_l (Q := Q) i (GinzburgHom.loop i) rfl

/-- `d t_i = ∑ ± s* s`, `s` over the double arrows that start at `i` -/
theorem d_tl (i : Q) : dG Q (tl i) = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), sg s • (db s.swap * db s) := by
  refine (d_loop i).trans ?_
  rw [localPreprojectiveRelator_def, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type, map_sum, map_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
  · rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]
    exact (neg_one_smul ℂ _).symm
  · rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow, ginzburgMap_ofArrow]
    exact (one_smul ℂ _).symm

/-- the arrows of the Ginzburg quiver that start at `i`: the loop and the double arrows -/
def outE (i : Q) : Unit ⊕ (Σ k : Q, (i ⟶ k) ⊕ (k ⟶ i)) ≃ (Σ k : GinzburgQuiver Q, (show GinzburgQuiver Q from i) ⟶ k) where
  toFun
    | .inl _ => ⟨i, GinzburgHom.loop i⟩
    | .inr ⟨k, s⟩ => ⟨k, GinzburgHom.double s⟩
  invFun
    | ⟨_, .loop _⟩ => .inl ()
    | ⟨k, .double s⟩ => .inr ⟨k, s⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl
  right_inv
    | ⟨_, .loop _⟩ => rfl
    | ⟨_, .double _⟩ => rfl

/-- the paths that start at `i` are free on the first arrow -/
theorem star_alg (i : Q) (m : Gm Q) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → Gm Q) (h : m * tl i + ∑ k, ∑ s, n k s * db s = 0) : m * ei i = 0 ∧ ∀ k s, n k s * ei k = 0 := by
  classical
  let : Fintype (Σ k : GinzburgQuiver Q, (show GinzburgQuiver Q from i) ⟶ k) := Fintype.ofEquiv _ (outE i)
  let f : (Σ k : GinzburgQuiver Q, (show GinzburgQuiver Q from i) ⟶ k) → Gm Q := fun a => Sum.elim (fun _ => m) (fun x => n x.1 x.2) ((outE i).symm a)
  have hf (x) : f (outE i x) = Sum.elim (fun _ => m) (fun x => n x.1 x.2) x := by
    show Sum.elim _ _ ((outE i).symm (outE i x)) = _
    rw [Equiv.symm_apply_apply]
  have h1 : ∑ a, f a * ofArrow a.2 = 0 := by
    rw [← (outE i).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
    refine Eq.trans ?_ h
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_unique, hf]; rfl
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hf]; rfl
  have h2 := sum_mul_ofArrow_eq_zero_iff.1 h1
  refine ⟨?_, fun k s => ?_⟩
  · have := h2 (outE i (.inl ()))
    rwa [hf] at this
  · have := h2 (outE i (.inr ⟨k, s⟩))
    rwa [hf] at this

/-- the left ideal of the arrows that start at `i` -/
def LI (i : Q) (y : Gm Q) : Prop := ∃ (m : Gm Q) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → Gm Q), y = m * tl i + ∑ k, ∑ s, n k s * db s

theorem LI_zero (i : Q) : LI i 0 := ⟨0, fun _ _ => 0, by simp⟩

theorem LI_add {i : Q} {x y : Gm Q} : LI i x → LI i y → LI i (x + y) := by
  rintro ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
  refine ⟨m + m', fun k s => n k s + n' k s, ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]; abel

theorem LI_mul {i : Q} (a : Gm Q) {x : Gm Q} : LI i x → LI i (a * x) := by
  rintro ⟨m, n, rfl⟩
  refine ⟨a * m, fun k s => a * n k s, ?_⟩
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem LI_smul {i : Q} (c : ℂ) {x : Gm Q} (h : LI i x) : LI i (c • x) := by
  have := LI_mul (c • (1 : Gm Q)) h
  rwa [smul_mul_assoc, one_mul] at this

theorem LI_db {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : LI i (db s) := by
  classical
  refine ⟨0, Function.update (fun _ _ => 0) k (Function.update (fun _ => 0) s 1), ?_⟩
  rw [zero_mul, zero_add, Finset.sum_eq_single k, Finset.sum_eq_single s, Function.update_self, Function.update_self, one_mul]
  · intro t _ ht; rw [Function.update_self, Function.update_of_ne ht, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl; rw [Function.update_of_ne hl]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem LI_tl (i : Q) : LI i (tl i) := ⟨1, fun _ _ => 0, by rw [one_mul]; simp only [zero_mul, Finset.sum_const_zero, add_zero]⟩

theorem LI_arrow (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), LI i ((ofArrow e : Gm Q) * ei i)
  | j, k, .double s => by
    by_cases hj : j = i
    · subst hj
      exact (db_r (Q := Q) s).symm ▸ LI_db (Q := Q) s
    · rw [arrow_r0 i _ hj]; exact LI_zero i
  | j, _, .loop _ => by
    by_cases hj : j = i
    · subst hj
      exact (tl_r (Q := Q) j).symm ▸ LI_tl (Q := Q) j
    · rw [arrow_r0 i _ hj]; exact LI_zero i

/-- `x e_i` lies in the left ideal of the arrows that start at `i`, up to the coefficient of `e_i` -/
theorem LI_all (i : Q) (x : Gm Q) : LI i (x * ei i - eps i x • ei i) := by
  induction x using induction_linear with
  | zero => simpa using LI_zero i
  | add x y hx hy =>
    have := LI_add hx hy
    rwa [show x * ei i - eps i x • ei i + (y * ei i - eps i y • ei i) = (x + y) * ei i - eps i (x + y) • ei i by rw [add_mul, map_add, add_smul]; abel] at this
  | single y c =>
    rw [single_eq_smul_ofPath, map_smul, smul_mul_assoc, smul_assoc, ← smul_sub]
    refine LI_smul c ?_
    obtain ⟨a, b, p⟩ := y
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath]
      by_cases ha : a = i
      · subst ha
        have h1 : ei (Q := Q) a * ei (Q := Q) a - eps (Q := Q) a (ei (Q := Q) a) • ei (Q := Q) a = 0 := by
          rw [eps_self (Q := Q) a, one_smul, sub_eq_zero]; exact ei_mul (Q := Q) a
        exact h1.symm ▸ LI_zero (Q := Q) a
      · have h1 : (vertexIdempotent ℂ a : Gm Q) * ei i - eps i (vertexIdempotent ℂ a) • ei i = 0 := by
          rw [show eps i (vertexIdempotent ℂ a) = 0 from eps_ne (Q := Q) (Ne.symm ha), zero_smul, sub_zero]; exact vertexIdempotent_mul_vertexIdempotent_of_ne ha
        rw [h1]; exact LI_zero _
    | cons p e ih =>
      rw [← ofArrow_mul_ofPath, map_mul, eps_arrow, zero_mul, zero_smul, sub_zero]
      have h1 := LI_add (LI_mul (ofArrow e) ih) (LI_smul (eps i (ofPath ⟨a, _, p⟩)) (LI_arrow i e))
      rwa [mul_sub, mul_smul_comm, sub_add_cancel, ← mul_assoc] at h1

theorem LI_of (i : Q) {x : Gm Q} (hx : eps i x = 0) : LI i (x * ei i) := by
  have := LI_all i x
  rwa [hx, zero_smul, sub_zero] at this

theorem star_reg (i : Q) : Star i (reg (gam Q)) := fun m n h => star_alg i m n h

theorem star_sub {i : Q} {M : Mdl (gam Q)} (h : Star i M) (U : Submodule (Gm Q)ᵐᵒᵖ M) (hU : ∀ p, ∀ x ∈ U, (DirectSum.decompose M.grading x p : M) ∈ U) (hd : ∀ x ∈ U, M.differential x ∈ U) :
    Star i (sub M U hU hd) := by
  intro m n h0
  have h1 := h m.1 (fun k s => (n k s).1) (by
    have := congrArg (U.subtype) h0
    rw [map_add, map_sum] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sum]; rfl)
  exact ⟨Subtype.ext h1.1, fun k s => Subtype.ext (h1.2 k s)⟩

theorem star_cone {i : Q} {M N : Mdl (gam Q)} (hM : Star i M) (hN : Star i N) (f : Cl M N) : Star i (cone f) := by
  intro m n h0
  have h1 := hM (m : M × N).1 (fun k s => (n k s : M × N).1) (by
    have := congrArg (LinearMap.fst (Gm Q)ᵐᵒᵖ M N) h0
    rw [map_zero, map_add, map_sum] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sum]; rfl)
  have h2 := hN (m : M × N).2 (fun k s => (n k s : M × N).2) (by
    have := congrArg (LinearMap.snd (Gm Q)ᵐᵒᵖ M N) h0
    rw [map_zero, map_add, map_sum] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sum]; rfl)
  exact ⟨Prod.ext h1.1 h2.1, fun k s => Prod.ext (h1.2 k s) (h2.2 k s)⟩

theorem star_shift {i : Q} {M : Mdl (gam Q)} (hM : Star i M) (n : ℤ) : Star i (M.shift n) := fun m k h => hM m k h

/-- **STEP 4** -/
theorem step4 : STEP4 Q := fun i k => ⟨star_sub (star_reg i) _ _ _, star_sub (star_reg i) _ _ _, star_cone (star_sub (star_reg i) _ _ _) (star_sub (star_reg i) _ _ _) _, fun _ n h => star_shift h n⟩

/-- `e_j ∈ G P_j` if `j ≠ i` -/
theorem ej_mem {i j : Q} (hj : j ≠ i) (F : Mdl (gam Q)) {x : F} (hx : op (ei j) • x = x) : x ∈ UJ (JI i) F := by
  rw [← hx]; exact UJ_mk _ F (eps_ne hj.symm) x

theorem UJ_Pm_ne {i j : Q} (hj : j ≠ i) (x : Pm j) : x ∈ UJ (JI i) (Pm j) := by
  have h1 : x = op x.1 • (⟨ei j, ei_mul j⟩ : Pm j) := Subtype.ext (show x.1 = ei j * x.1 from x.2.symm)
  rw [h1]
  exact Submodule.smul_mem _ _ (ej_mem hj (Pm j) (Subtype.ext (ei_mul j)))

theorem UJ_Pm_i (i : Q) (x : Pm i) : x ∈ UJ (JI i) (Pm i) ↔ eps i x.1 = 0 := by
  constructor
  · intro hx
    refine UJ_ind (JI i) (Pm i) (p := fun x => eps i x.1 = 0) (fun a ha x => ?_) (map_zero _) (fun x y hx hy => ?_) hx
    · show eps i (x.1 * a) = 0
      rw [map_mul, show eps i a = 0 from ha, mul_zero]
    · show eps i (x.1 + y.1) = 0
      rw [map_add, hx, hy, add_zero]
  · intro hx
    have h1 : x = op x.1 • (⟨ei i, ei_mul i⟩ : Pm i) := Subtype.ext (show x.1 = ei i * x.1 from x.2.symm)
    rw [h1]; exact UJ_mk _ _ hx _

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the map `I_i → G P_i`, the identity on the elements -/
noncomputable def J1 (i : Q) : Cl (Im i) (GM (JI i) (Pm i)) :=
  closedHomOf (M := Im i) (N := GM (JI i) (Pm i))
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, (UJ_Pm_i i _).2 x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (fun p x hx => hx) fun x => rfl

theorem J1_apply (i : Q) (x : Im i) : (closedHom (J1 i) x).1.1 = x.1 :=
  congrArg (fun t : GM (JI i) (Pm i) => t.1.1) (LinearMap.congr_fun (closedHom_closedHomOf (M := Im i) (N := GM (JI i) (Pm i)) _ _ _) x)

/-- the map `G P_i → I_i`, the identity on the elements -/
noncomputable def J2 (i : Q) : Cl (GM (JI i) (Pm i)) (Im i) :=
  closedHomOf (M := GM (JI i) (Pm i)) (N := Im i)
    { toFun := fun x => ⟨x.1.1, x.1.2, (UJ_Pm_i i _).1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (fun p x hx => hx) fun x => rfl

theorem J2_apply (i : Q) (x : GM (JI i) (Pm i)) : (closedHom (J2 i) x).1 = x.1.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := GM (JI i) (Pm i)) (N := Im i) _ _ _) x)

/-- the isomorphism `G P_i = I_i` -/
noncomputable def GPi (i : Q) : Hof (GM (JI i) (Pm i)) ≅ Hof (Im i) where
  hom := Hm (J2 i)
  inv := Hm (J1 i)
  hom_inv_id := by
    refine (Hm_comp _ _).symm.trans (Eq.trans ?_ (Hm_id _))
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_comp, closedHom_id]
    exact Subtype.ext (Subtype.ext ((J1_apply i _).trans (J2_apply i x)))
  inv_hom_id := by
    refine (Hm_comp _ _).symm.trans (Eq.trans ?_ (Hm_id _))
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_comp, closedHom_id]
    exact Subtype.ext ((J2_apply i _).trans (J1_apply i x))

/-- the map `P_j → G P_j` for `j ≠ i`, the identity on the elements -/
noncomputable def J3 {i j : Q} (hj : j ≠ i) : Cl (Pm j) (GM (JI i) (Pm j)) :=
  closedHomOf (M := Pm j) (N := GM (JI i) (Pm j))
    { toFun := fun x => ⟨x, UJ_Pm_ne hj x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (fun p x hx => hx) fun x => rfl

theorem J3_apply {i j : Q} (hj : j ≠ i) (x : Pm j) : (closedHom (J3 hj) x).1 = x :=
  congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := Pm j) (N := GM (JI i) (Pm j)) _ _ _) x)

/-- the isomorphism `G P_j = P_j`, `j ≠ i` -/
noncomputable def GPj {i j : Q} (hj : j ≠ i) : Hof (GM (JI i) (Pm j)) ≅ Hof (Pm j) where
  hom := Hm (Gi (JI i) (Pm j))
  inv := Hm (J3 hj)
  hom_inv_id := by
    refine (Hm_comp _ _).symm.trans (Eq.trans ?_ (Hm_id _))
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_comp, closedHom_id]
    exact Subtype.ext ((J3_apply hj _).trans (Gi_apply (JI i) (Pm j) x))
  inv_hom_id := by
    refine (Hm_comp _ _).symm.trans (Eq.trans ?_ (Hm_id _))
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_comp, closedHom_id]
    exact (Gi_apply (JI i) (Pm j) _).trans (J3_apply hj x)

/-- **STEP 2** -/
theorem step2 : STEP2 Q := fun i => by
  refine ⟨fun j hj => ⟨GPj hj, rfl⟩, ⟨GPi i, ?_⟩, fun j => ?_⟩
  · refine (Hm_comp _ _).symm.trans ?_
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_comp]
    exact Subtype.ext ((incl_apply i _).trans ((J2_apply i x).trans (congrArg Subtype.val (Gi_apply (JI i) (Pm i) x)).symm))
  · by_cases hj : j = i
    · subst hj
      exact (KProj (gam Q)).prop_of_iso (GPi j).symm (kproj_I j)
    · exact (KProj (gam Q)).prop_of_iso (GPj hj).symm (kproj_P j)

section Maps

variable {F : Mdl (gam Q)}

/-- the closed map `x ↦ m x` from `P_j`, for a cocycle `m` of degree 0 -/
noncomputable def Pc (j : Q) (m : F) (hm : m ∈ F.grading 0) (hd : F.differential m = 0) : Cl (Pm j) F :=
  closedHomOf (M := Pm j) (N := F)
    { toFun := fun x => op x.1 • m
      map_add' := fun x y => by
        show op (x.1 + y.1) • m = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • m = c • op x.1 • m
        rw [op_mul, op_unop, mul_smul] }
    (fun p x hx => act_mem F (add_zero p) (show x.1 ∈ Gr Q p from hx) hm)
    fun x => by
      show F.differential (op x.1 • m) = op (dG Q x.1) • m
      rw [F.isCurvedDGRightModule.leibniz hm, hd, smul_zero, zero_add, Int.negOnePow_zero, one_smul]

theorem Pc_apply (j : Q) (m : F) (hm : m ∈ F.grading 0) (hd : F.differential m = 0) (x : Pm j) : closedHom (Pc j m hm hd) x = op x.1 • m :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := Pm j) (N := F) _ _ _) x

/-- the generator `e_j` of `P_j` -/
noncomputable def eP (j : Q) : Pm j := ⟨ei j, ei_mul j⟩

theorem eP_act (j : Q) (x : Pm j) : op x.1 • eP j = x := Subtype.ext (show ei j * x.1 = x.1 from x.2)

theorem eP_d (j : Q) : (Pm j).differential (eP j) = 0 := Subtype.ext (d_ei j)

theorem eP_mem (j : Q) : eP j ∈ (Pm j).grading 0 := ei_mem j

/-- each closed map from `P_j` is `x ↦ m x` -/
theorem Pc_all (j : Q) (g : Cl (Pm j) F) : ∃ (m : F) (hm : m ∈ F.grading 0) (hd : F.differential m = 0), op (ei j) • m = m ∧ g = Pc j m hm hd := by
  refine ⟨closedHom g (eP j), closedHom_mem g (eP_mem j), (differential_closedHom g _).trans (by rw [eP_d, map_zero]), ?_, closedHom_ext fun x => ?_⟩
  · rw [← map_smul]; exact congrArg _ (eP_act j (eP j))
  · rw [Pc_apply, ← map_smul, eP_act]

/-- if `m = dq` then `x ↦ m x` is homotopic to 0 -/
theorem Pc_zero (j : Q) {m : F} (hm : m ∈ F.grading 0) (hd : F.differential m = 0) {q : F} (hq : q ∈ F.grading (-1)) (h : F.differential q = m) : Hm (Pc j m hm hd) = 0 := by
  let K : Pm j →ₗ[(Gm Q)ᵐᵒᵖ] F :=
    { toFun := fun x => op x.1 • q
      map_add' := fun x y => by
        show op (x.1 + y.1) • q = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • q = c • op x.1 • q
        rw [op_mul, op_unop, mul_smul] }
  refine (hm_zero_iff _).2 ⟨⟨K, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => act_mem F rfl (show x.1 ∈ Gr Q p from hx) hq)⟩, fun x => ?_⟩
  rw [Pc_apply, ← h]
  show _ = F.differential (op x.1 • q) + op (dG Q x.1) • q
  rw [F.isCurvedDGRightModule.leibniz hq, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]; abel

end Maps

/-- a homotopy after a closed map -/
noncomputable def kpre {L M N : Mdl (gam Q)} (a : Cl L M) (k : Cm M N) : Cm L N :=
  ⟨k.1.comp (closedHom a), dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => dgRightModuleCochains.map_mem k (closedHom_mem a hx))⟩

theorem dec_sum {ι : Type} (E : Mdl (gam Q)) (p : ℤ) (s : Finset ι) (f : ι → E) : dec E p (∑ x ∈ s, f x) = ∑ x ∈ s, dec E p (f x) :=
  map_sum (⟨⟨dec E p, dec_zero E p⟩, dec_add E p⟩ : E →+ E) f s

theorem act_mul {F : Mdl (gam Q)} (a b : Gm Q) (x : F) : op (a * b) • x = op b • op a • x := by rw [op_mul, mul_smul]

theorem UJ_rep0 {i : Q} {F : Mdl (gam Q)} {y : F} (hy : y ∈ UJ (JI i) F) :
    ∃ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), op (ei i) • y = op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s := by
  refine UJ_ind (JI i) F (p := fun y => ∃ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), op (ei i) • y = op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s) (fun a ha x => ?_) ?_ ?_ hy
  · obtain ⟨u, n, h⟩ := LI_of i ((mem_JI i a).1 ha)
    refine ⟨op u • x, fun k s => op (n k s) • x, ?_⟩
    rw [← act_mul, h, MulOpposite.op_add, add_smul, act_mul, Finset.op_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [Finset.op_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ => act_mul _ _ _
  · exact ⟨0, fun _ _ => 0, by simp⟩
  · rintro x y ⟨m, n, h⟩ ⟨m', n', h'⟩
    refine ⟨m + m', fun k s => n k s + n' k s, ?_⟩
    rw [smul_add, h, h']
    simp only [smul_add, Finset.sum_add_distrib]; abel

/-- a homogeneous element `y = y e_i` of `F J` is `m t_i + ∑ n_s s`, with `m = m e_i` and `n_s = n_s e_k` homogeneous -/
theorem UJ_rep {i : Q} {F : Mdl (gam Q)} {y : F} (hy : y ∈ UJ (JI i) F) {p : ℤ} (hp : y ∈ F.grading p) (he : op (ei i) • y = y) :
    ∃ (m : F) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F), m ∈ F.grading (p + (NN - 1)) ∧ op (ei i) • m = m ∧ (∀ k s, n k s ∈ F.grading (p - dgs s) ∧ op (ei k) • n k s = n k s) ∧
      y = op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s := by
  obtain ⟨m, n, h⟩ := UJ_rep0 hy
  refine ⟨op (ei i) • dec F (p + (NN - 1)) m, fun k s => op (ei k) • dec F (p - dgs s) (n k s), act_mem F (zero_add _) (ei_mem i) (SetLike.coe_mem _), by rw [← act_mul, ei_mul],
    fun k s => ⟨act_mem F (zero_add _) (ei_mem k) (SetLike.coe_mem _), by rw [← act_mul, ei_mul]⟩, ?_⟩
  have h1 : dec F p y = y := DirectSum.decompose_of_mem_same _ hp
  rw [he] at h
  rw [← h1, h, dec_add, dec_sum, dec_smul F (loop_mem i) (p + (NN - 1)) p (by ring), ← act_mul, tl_l]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [dec_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dec_smul F (db_mem s) (p - dgs s) p (by ring), ← act_mul, db_l]

/-- the action of `d t_i` -/
theorem act_dtl {F : Mdl (gam Q)} (i : Q) (y : F) : op (dG Q (tl i)) • y = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • op (db s.swap) • y) := by
  rw [d_tl, Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [op_smul, smul_assoc, act_mul, smul_comm]

/-- the differential of `m t_i + ∑ n_s s` -/
theorem d_rep {F : Mdl (gam Q)} {i : Q} {p : ℤ} {m : F} (hm : m ∈ F.grading p) (n : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → F) :
    F.differential (op (tl i) • m + ∑ k, ∑ s, op (db s) • n k s) = op (tl i) • F.differential m + ∑ k, ∑ s, op (db s) • (F.differential (n k s) + p.negOnePow • sg s • op (db s.swap) • m) := by
  rw [map_add, F.isCurvedDGRightModule.leibniz hm, act_dtl, map_sum, add_assoc]
  refine congrArg _ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [F.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_double s), smul_add, add_comm, smul_comm]

/-- `t_i` in `I_i` -/
noncomputable def tI (i : Q) : Im i := ⟨tl i, tl_l i, eps_arrow i _⟩

/-- the double arrow `s* : k → i` in `I_i`, for `s : i → k` -/
noncomputable def cI {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : Im i := ⟨db s.swap, db_l s.swap, eps_arrow i _⟩

theorem tI_mem (i : Q) : tI i ∈ (Im i).grading (1 - NN) := loop_mem i

theorem tI_e (i : Q) : op (ei i) • tI i = tI i := Subtype.ext (tl_r i)

theorem cI_e {i k : Q} (s : (i ⟶ k) ⊕ (k ⟶ i)) : op (ei k) • cI s = cI s := Subtype.ext (db_r s.swap)

theorem tI_d (i : Q) : (Im i).differential (tI i) = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • cI s) := by
  refine Subtype.ext ((d_tl i).trans ?_)
  have h1 := map_sum (IU i).subtype (fun k => ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • cI s)) Finset.univ
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1.symm
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (map_sum (IU i).subtype _ _).symm
  show _ = (sg s • db s.swap) * db s
  rw [smul_mul_assoc]

/-- a right linear map on `d t_i` -/
theorem map_tI_d {i : Q} {N : Mdl (gam Q)} (φ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) : φ ((Im i).differential (tI i)) = ∑ k, ∑ s : (i ⟶ k) ⊕ (k ⟶ i), op (db s) • (sg s • φ (cI s)) := by
  rw [tI_d, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, LinearMap.map_smul_of_tower]

theorem xe_db {i j : Q} (r : (j ⟶ i) ⊕ (i ⟶ j)) : xe i (GinzburgHom.double r) = cI r.swap :=
  Subtype.ext ((arrow_l (Q := Q) i (GinzburgHom.double r) rfl).trans (by show db r = db r.swap.swap; rw [Sum.swap_swap]))

theorem xe_tl (i : Q) : xe i (GinzburgHom.loop i) = tI i := Subtype.ext (arrow_l (Q := Q) i (GinzburgHom.loop i) rfl)

theorem xe_zero {N : Mdl (gam Q)} : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k) (φ : Im (Q := Q) k →ₗ[(Gm Q)ᵐᵒᵖ] N) (h1 : φ (tI (Q := Q) k) = 0) (h2 : ∀ l (s : ((show Q from k) ⟶ l) ⊕ (l ⟶ (show Q from k))), φ (cI (Q := Q) s) = 0), φ (xe (Q := Q) k e) = 0
  | j, k, .double r, φ, _, h2 => (congrArg φ (xe_db (Q := Q) r)).trans (h2 _ _)
  | k, _, .loop _, φ, h1, _ => (congrArg φ (xe_tl (Q := Q) k)).trans h1

/-- a right linear map on `I_i` that is 0 on `t_i` and on the double arrows into `i` is 0 -/
theorem Im_ext {i : Q} {N : Mdl (gam Q)} (φ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] N) (h1 : φ (tI i) = 0) (h2 : ∀ k (s : (i ⟶ k) ⊕ (k ⟶ i)), φ (cI s) = 0) (x : Im i) : φ x = 0 := by
  refine I_ext i φ (T := Ar Q) ?_ x (IU_le i x.2)
  rintro _ ⟨j, k, e, rfl⟩
  refine ⟨(xe i e).2, ?_⟩
  show φ (xe i e) = 0
  by_cases hk : k = i
  · subst hk
    exact xe_zero e φ h1 h2
  · have : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
    rw [this, map_zero]

/-- one to one: if `w ↦ m w` on `I_i` is the boundary of a homotopy with values in `F J`, then `m` is a boundary -/
theorem key_inj {i : Q} {F : Mdl (gam Q)} (hF : Star i F) {m : F} (hme : op (ei i) • m = m) (k : Cm (Im i) (GM (JI i) F))
    (hk : ∀ w : Im i, op w.1 • m = F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) : ∃ q ∈ F.grading (-1), op (ei i) • q = q ∧ F.differential q = m := by
  have h1 : (k.1 (tI i)).1 ∈ F.grading (1 - NN + -1) := dgRightModuleCochains.map_mem k (tI_mem i)
  have h2 : op (ei i) • (k.1 (tI i)).1 = (k.1 (tI i)).1 := congrArg Subtype.val ((map_smul k.1 (op (ei i)) (tI i)).symm.trans (congrArg k.1 (tI_e i)))
  obtain ⟨q, p, hq, hqe, -, h3⟩ := UJ_rep (k.1 (tI i)).2 h1 h2
  rw [show (1 - NN + -1 + (NN - 1) : ℤ) = -1 by ring] at hq
  refine ⟨q, hq, hqe, ?_⟩
  have h4 := hk (tI i)
  have h5 : (k.1 ((Im i).differential (tI i))).1 = ∑ l, ∑ s : (i ⟶ l) ⊕ (l ⟶ i), op (db s) • (sg s • (k.1 (cI s)).1) := by
    refine (congrArg Subtype.val (map_tI_d k.1)).trans ?_
    refine (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun s _ => rfl)
  rw [h3, d_rep hq, h5] at h4
  have h6 := hF (F.differential q - m) (fun l s => F.differential (p l s) + (-1 : ℤ).negOnePow • sg s • op (db s.swap) • q + sg s • (k.1 (cI s)).1) (by
    simp only [smul_add, smul_sub, Finset.sum_add_distrib] at h4 ⊢
    rw [show op (tl i) • m = op (tI i).1 • m from rfl, h4]; abel)
  have h7 := h6.1
  rw [smul_sub, hme, ← F.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hqe] at h7
  exact sub_eq_zero.1 h7

section Ext0

variable (i : Q) {N : Type} [Zero N] (nc : ∀ j : Q, (j ⟶ i) ⊕ (i ⟶ j) → N)

open Classical in
/-- values on the double arrows into `i`, continued by 0 to all arrows -/
noncomputable def ext0 : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → N
  | j, k, .double r => if h : k = i then nc j (h ▸ r) else 0
  | _, _, .loop _ => 0

theorem ext0_db (j : Q) (r : (j ⟶ i) ⊕ (i ⟶ j)) : ext0 i nc j i (GinzburgHom.double r) = nc j r := dite_eq_left rfl

theorem ext0_tl : ext0 i nc i i (GinzburgHom.loop i) = 0 := rfl

theorem ext0_mem {p : ∀ (j k : GinzburgQuiver Q), (j ⟶ k) → N → Prop} (h0 : ∀ j k e, p j k e 0) (h1 : ∀ j r, p j i (GinzburgHom.double r) (nc j r)) : ∀ j k e, p j k e (ext0 i nc j k e)
  | j, k, .double r => by
    by_cases h : k = i
    · subst h
      exact (ext0_db (Q := Q) k nc j r).symm ▸ h1 j r
    · have : ext0 i nc j k (GinzburgHom.double r) = 0 := dite_eq_right h
      rw [this]; exact h0 _ _ _
  | _, _, .loop _ => h0 _ _ _

end Ext0

/-- onto: each closed map `I_i → F J` is homotopic to `w ↦ m w` for a cocycle `m = m e_i` of degree 0 in `F` -/
theorem key_surj {i : Q} (hi : IsEmpty (i ⟶ i)) {F : Mdl (gam Q)} (hF : Star i F) (f : Cl (Im i) (GM (JI i) F)) :
    ∃ m ∈ F.grading 0, op (ei i) • m = m ∧ F.differential m = 0 ∧ ∃ k : Cm (Im i) (GM (JI i) F),
      ∀ w : Im i, (closedHom f w).1 = op w.1 • m + (F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) := by
  have h1 : (closedHom f (tI i)).1 ∈ F.grading (1 - NN) := closedHom_mem f (tI_mem i)
  have h2 : op (ei i) • (closedHom f (tI i)).1 = (closedHom f (tI i)).1 := congrArg Subtype.val ((map_smul (closedHom f) (op (ei i)) (tI i)).symm.trans (congrArg (closedHom f) (tI_e i)))
  obtain ⟨m, n, hm, hme, hn, h3⟩ := UJ_rep (closedHom f (tI i)).2 h1 h2
  rw [show (1 - NN + (NN - 1) : ℤ) = 0 by ring] at hm
  have hne : ∀ k : Q, (i ⟶ k) ⊕ (k ⟶ i) → k ≠ i := fun k s h => by
    subst h
    rcases s with a | a <;> exact hi.false a
  let nc : ∀ j : Q, (j ⟶ i) ⊕ (i ⟶ j) → GM (JI i) F := fun j r => sg r.swap • ⟨n j r.swap, ej_mem (hne j r.swap) F (hn j r.swap).2⟩
  have hnc : ∀ j k e, ext0 i nc j k e ∈ (GM (JI i) F).grading (dgN (Q := Q) e - 1) := by
    refine ext0_mem (Q := Q) i nc (p := fun j k e x => x ∈ (GM (JI i) F).grading (dgN (Q := Q) e - 1)) (fun _ _ _ => Submodule.zero_mem _) fun j r => ?_
    refine Submodule.smul_mem _ _ ?_
    show n j r.swap ∈ F.grading _
    have h4 := (hn j r.swap).1
    have h5 := dgs_swap r
    rwa [show (1 - NN - dgs r.swap : ℤ) = dgN (Q := Q) (GinzburgHom.double r) - 1 by rw [deg_db]; omega] at h4
  let k0 : Cm (Im i) (GM (JI i) F) := KI (ext0 i nc) hnc i
  have hk0 (x : Im i) : k0.1 x = Kf (ext0 i nc) x.1 := rfl
  have hk1 : k0.1 (tI i) = 0 := by
    have := Kf_arrow (ext0 i nc) (GinzburgHom.loop i) 1
    rw [mul_one, mul_one, ext0_tl, smul_zero] at this
    exact this
  have hk2 {l : Q} (s : (i ⟶ l) ⊕ (l ⟶ i)) : (k0.1 (cI s)).1 = sg s • n l s := by
    have h4 := Kf_arrow (ext0 i nc) (GinzburgHom.double s.swap) 1
    rw [mul_one, mul_one, ext0_db] at h4
    refine (congrArg Subtype.val ((hk0 (cI s)).trans h4)).trans ?_
    show op (ei l) • (sg s.swap.swap • n l s.swap.swap) = _
    rw [Sum.swap_swap, smul_comm, (hn l s).2]
  let B := closedHomotopyBoundary k0
  have hB (x : Im i) : closedHom B x = (GM (JI i) F).differential (k0.1 x) + k0.1 ((Im i).differential x) := closedHom_closedHomotopyBoundary_apply _ x
  let φ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] F := (UJ (JI i) F).subtype.comp (closedHom f - closedHom B)
  have hφ (x : Im i) : φ x = (closedHom f x).1 - (closedHom B x).1 := rfl
  have hφd (x : Im i) : F.differential (φ x) = φ ((Im i).differential x) := by
    rw [hφ, hφ, map_sub]
    exact congrArg₂ (· - ·) (congrArg Subtype.val (differential_closedHom f x)) (congrArg Subtype.val (differential_closedHom B x))
  have h5 : (k0.1 ((Im i).differential (tI i))).1 = ∑ l, ∑ s : (i ⟶ l) ⊕ (l ⟶ i), op (db s) • n l s := by
    refine (congrArg Subtype.val (map_tI_d k0.1)).trans ?_
    refine (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    refine (map_sum (UJ (JI i) F).subtype _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    show op (db s) • (sg s • (k0.1 (cI s)).1) = _
    rw [hk2, smul_smul, sg_sq, one_smul]
  have h6 : φ (tI i) = op (tl i) • m := by
    rw [hφ, hB, hk1, map_zero, zero_add, h5, h3]; abel
  have h7 := hφd (tI i)
  rw [h6, map_tI_d φ, F.isCurvedDGRightModule.leibniz hm, act_dtl, Int.negOnePow_zero, one_smul] at h7
  have h8 := hF (F.differential m) (fun l s => sg s • (op (db s.swap) • m - φ (cI s))) (by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← add_sub_assoc, h7, sub_self])
  have hdm : F.differential m = 0 := by
    have := h8.1
    rwa [← F.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hme] at this
  have hφc {l : Q} (s : (i ⟶ l) ⊕ (l ⟶ i)) : φ (cI s) = op (db s.swap) • m := by
    have h9 := congrArg (sg s • ·) (h8.2 l s)
    simp only [smul_zero] at h9
    rw [smul_comm (sg s) (op (ei l)), smul_smul, sg_sq, one_smul, smul_sub, ← act_mul, db_r, ← map_smul, cI_e, sub_eq_zero] at h9
    exact h9.symm
  let μ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] F :=
    { toFun := fun x => op x.1 • m
      map_add' := fun x y => by
        show op (x.1 + y.1) • m = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • m = c • op x.1 • m
        rw [op_mul, op_unop, mul_smul] }
  have h10 (x : Im i) : φ x = op x.1 • m := by
    have := Im_ext (φ - μ) (by rw [LinearMap.sub_apply, h6]; exact sub_self _) (fun l s => by rw [LinearMap.sub_apply, hφc]; exact sub_self _) x
    rw [LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  refine ⟨m, hm, hme, hdm, k0, fun w => ?_⟩
  have h11 := h10 w
  rw [hφ, hB, sub_eq_iff_eq_add] at h11
  exact h11

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem Gc_Pc {i j : Q} {F : Mdl (gam Q)} {m : F} (hm : m ∈ F.grading 0) (hd : F.differential m = 0) (x : GM (JI i) (Pm j)) :
    (closedHom (Gc (JI i) (Pc j m hm hd)) x).1 = op x.1.1 • m := (Gc_apply _ _ x).trans (Pc_apply j m hm hd x.1)

/-- **(KEY)**, steps 2, 3 -/
theorem key : KEY Q := by
  intro i hi F hF j
  have hz : ∀ f : Hof (Pm j) ⟶ Hof F, (GI i).map f = 0 → f = 0 := by
    intro f h
    obtain ⟨g, rfl⟩ := rep f
    obtain ⟨m, hm, hd, hme, rfl⟩ := Pc_all j g
    obtain ⟨k, hk⟩ := (hm_zero_iff _).1 ((GF_map (JI i) (Pc j m hm hd)).symm.trans h)
    have hk' (x : GM (JI i) (Pm j)) : op x.1.1 • m = F.differential (k.1 x).1 + (k.1 ((GM (JI i) (Pm j)).differential x)).1 := (Gc_Pc hm hd x).symm.trans (congrArg Subtype.val (hk x))
    by_cases hj : j = i
    · subst hj
      obtain ⟨q, hq, -, hq'⟩ := key_inj hF hme (kpre (J1 j) k) fun w => by
        have h1 := hk' (closedHom (J1 j) w)
        rw [J1_apply, differential_closedHom] at h1
        exact h1
      exact Pc_zero j hm hd hq hq'
    · let e : GM (JI i) (Pm j) := ⟨eP j, UJ_Pm_ne hj _⟩
      have h1 := hk' e
      have h2 : (GM (JI i) (Pm j)).differential e = 0 := Subtype.ext (eP_d j)
      rw [h2, map_zero] at h1
      have h3 : (k.1 e).1 ∈ F.grading (0 + -1) := dgRightModuleCochains.map_mem k (show e ∈ (GM (JI i) (Pm j)).grading 0 from eP_mem j)
      exact Pc_zero j hm hd (by rwa [zero_add] at h3) ((add_zero _).symm.trans (h1.symm.trans hme))
  refine ⟨fun f g h => sub_eq_zero.1 (hz (f - g) (((GI i).map_sub).trans (sub_eq_zero.2 h))), fun g => ?_⟩
  obtain ⟨g, rfl⟩ := rep (M := GM (JI i) (Pm j)) (N := GM (JI i) F) g
  by_cases hj : j = i
  · subst hj
    obtain ⟨m, hm, hme, hd, k, hk⟩ := key_surj hi hF (J1 j ≫ g)
    refine ⟨Hm (Pc j m hm hd), (GF_map (JI j) _).trans ((quotient_map_eq_iff_exists_homotopy _ _).2 ⟨-kpre (J2 j) k, fun x => Subtype.ext ?_⟩)⟩
    have h1 := hk (closedHom (J2 j) x)
    have h2 : closedHom (J1 j) (closedHom (J2 j) x) = x := Subtype.ext (Subtype.ext ((J1_apply j _).trans (J2_apply j x)))
    have h3 : closedHom (J1 j ≫ g) (closedHom (J2 j) x) = closedHom g x := (LinearMap.congr_fun (closedHom_comp (J1 j) g) _).trans (congrArg (closedHom g) h2)
    rw [h3, J2_apply, differential_closedHom] at h1
    show (closedHom (Gc (JI j) (Pc j m hm hd)) x).1 - (closedHom g x).1 = F.differential (-(k.1 (closedHom (J2 j) x)).1) + -(k.1 (closedHom (J2 j) ((GM (JI j) (Pm j)).differential x))).1
    rw [Gc_Pc, h1, map_neg]; abel
  · let e : GM (JI i) (Pm j) := ⟨eP j, UJ_Pm_ne hj _⟩
    have h1 : (closedHom g e).1 ∈ F.grading 0 := closedHom_mem g (show e ∈ (GM (JI i) (Pm j)).grading 0 from eP_mem j)
    have h2 : (GM (JI i) (Pm j)).differential e = 0 := Subtype.ext (eP_d j)
    have h3' : (GM (JI i) F).differential (closedHom g e) = 0 := (differential_closedHom g e).trans (by rw [h2, map_zero])
    have h3 : F.differential (closedHom g e).1 = 0 := congrArg Subtype.val h3'
    refine ⟨Hm (Pc j _ h1 h3), (GF_map (JI i) _).trans (congrArg Hm (closedHom_ext fun x => Subtype.ext ?_))⟩
    rw [Gc_Pc]
    have h4 : op x.1.1 • e = x := Subtype.ext (eP_act j x.1)
    exact congrArg Subtype.val ((map_smul (closedHom g) (op x.1.1) e).symm.trans (congrArg (closedHom g) h4))

/-- **KEY, the text of the interface**: no loop at `i`; `G` is bijective on the maps from `P_j` to the shifts of `S_k` -/
theorem keys : KEYS Q := fun i hi j k n => key i hi ((Sm k).shift n) (star_shift (step4 i k).2.2.1 n) j

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- one to one, on the elements: if `w ↦ m w` on `I_i` is the boundary of a homotopy with values in `F J`, then `m` is a boundary -/
theorem ff_inj {i : Q} {F : Mdl (gam Q)} (hF : KeyAt i i F) {m : F} (hm : m ∈ F.grading 0) (hd : F.differential m = 0) (hme : op (ei i) • m = m) (k : Cm (Im i) (GM (JI i) F))
    (hk : ∀ w : Im i, op w.1 • m = F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) : ∃ q ∈ F.grading (-1), op (ei i) • q = q ∧ F.differential q = m := by
  have h1 : Hm (Pc i m hm hd) = 0 := by
    refine hF.1 (Eq.trans (GF_map (JI i) (Pc i m hm hd)) (Eq.trans ?_ ((GI i).map_zero _ _).symm))
    refine (hm_zero_iff _).2 ⟨kpre (J2 i) k, fun x => Subtype.ext ?_⟩
    have h2 := hk (closedHom (J2 i) x)
    rw [J2_apply, differential_closedHom] at h2
    exact (Gc_Pc hm hd x).trans h2
  obtain ⟨k', hk'⟩ := (hm_zero_iff _).1 h1
  have h2 := hk' (eP i)
  rw [Pc_apply, eP_d, map_zero, add_zero] at h2
  have h3 : k'.1 (eP i) ∈ F.grading (0 + -1) := dgRightModuleCochains.map_mem k' (eP_mem i)
  rw [zero_add] at h3
  exact ⟨_, h3, (map_smul k'.1 (op (ei i)) (eP i)).symm.trans (congrArg k'.1 (eP_act i (eP i))), h2.symm.trans hme⟩

/-- onto, on the elements: each closed map `I_i → F J` is homotopic to `w ↦ m w` for a cocycle `m = m e_i` of degree 0 in `F` -/
theorem ff_surj {i : Q} {F : Mdl (gam Q)} (hF : KeyAt i i F) (f : Cl (Im i) (GM (JI i) F)) :
    ∃ m ∈ F.grading 0, op (ei i) • m = m ∧ F.differential m = 0 ∧ ∃ k : Cm (Im i) (GM (JI i) F),
      ∀ w : Im i, (closedHom f w).1 = op w.1 • m + (F.differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) := by
  obtain ⟨g, hg⟩ := hF.2 (Hm (J2 i ≫ f))
  obtain ⟨g, rfl⟩ := rep g
  obtain ⟨m, hm, hd, hme, rfl⟩ := Pc_all i g
  obtain ⟨k, hk⟩ : ∃ k : Cm (GM (JI i) (Pm i)) (GM (JI i) F), ∀ x, closedHom (J2 i ≫ f) x - closedHom (Gc (JI i) (Pc i m hm hd)) x = (GM (JI i) F).differential (k.1 x) + k.1 ((GM (JI i) (Pm i)).differential x) :=
    (quotient_map_eq_iff_exists_homotopy _ _).1 (hg.symm.trans (GF_map (JI i) (Pc i m hm hd)))
  refine ⟨m, hm, hme, hd, kpre (J1 i) k, fun w => ?_⟩
  have h1 := congrArg Subtype.val (hk (closedHom (J1 i) w))
  have h2 : closedHom (J2 i) (closedHom (J1 i) w) = w := Subtype.ext ((J2_apply i _).trans (J1_apply i w))
  have h3 : closedHom (J2 i ≫ f) (closedHom (J1 i) w) = closedHom f w := (LinearMap.congr_fun (closedHom_comp (J2 i) f) _).trans (congrArg (closedHom f) h2)
  rw [h3, differential_closedHom] at h1
  have h4 : (closedHom f w).1 - (closedHom (Gc (JI i) (Pc i m hm hd)) (closedHom (J1 i) w)).1 = F.differential (k.1 (closedHom (J1 i) w)).1 + (k.1 (closedHom (J1 i) ((Im i).differential w))).1 := h1
  rw [Gc_Pc, J1_apply, sub_eq_iff_eq_add'] at h4
  exact h4

/-- a closed map into `F J` from its values in `F` -/
theorem mkCl {i : Q} {L F : Mdl (gam Q)} (φ : L →ₗ[(Gm Q)ᵐᵒᵖ] F) (h1 : ∀ x, φ x ∈ UJ (JI i) F) (h2 : ∀ p x, x ∈ L.grading p → φ x ∈ F.grading p) (h3 : ∀ x, F.differential (φ x) = φ (L.differential x)) :
    ∃ g : Cl L (GM (JI i) F), ∀ x, (closedHom g x).1 = φ x :=
  ⟨closedHomOf (M := L) (N := GM (JI i) F) (φ.codRestrict (UJ (JI i) F) h1) (fun p x hx => h2 p x hx) fun x => Subtype.ext (h3 x),
    fun x => congrArg Subtype.val (LinearMap.congr_fun (closedHom_closedHomOf (M := L) (N := GM (JI i) F) _ _ _) x)⟩

/-- a homotopy with values in `F J` from its values in `F` -/
theorem mkCm {i : Q} {L F : Mdl (gam Q)} (φ : L →ₗ[(Gm Q)ᵐᵒᵖ] F) (h1 : ∀ x, φ x ∈ UJ (JI i) F) (h2 : ∀ p x, x ∈ L.grading p → φ x ∈ F.grading (p + -1)) :
    ∃ k : Cm L (GM (JI i) F), ∀ x, (k.1 x).1 = φ x :=
  ⟨⟨φ.codRestrict (UJ (JI i) F) h1, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => h2 p x hx)⟩, fun x => rfl⟩

/-- the right linear map `w ↦ x w` on a right ideal -/
noncomputable def lmul {F : Mdl (gam Q)} (U : Submodule (Gm Q)ᵐᵒᵖ (Gm Q)) (x : F) : U →ₗ[(Gm Q)ᵐᵒᵖ] F where
  toFun w := op w.1 • x
  map_add' a b := by
    show op (a.1 + b.1) • x = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' c a := by
    show op (a.1 * c.unop) • x = c • op a.1 • x
    rw [op_mul, op_unop, mul_smul]

/-- the map `(w, u) ↦ x w + y u` on `S_i` -/
noncomputable def two {i : Q} {F : Mdl (gam Q)} (x y : F) : (Im i × Pm i) →ₗ[(Gm Q)ᵐᵒᵖ] F := (lmul (IU i) x).coprod (lmul (PU i) y)

section Beta

variable {i : Q} {M : Mdl (gam Q)}

/-- the degrees of the two components in `S_i` -/
theorem Sm_gr {p : ℤ} {w : Im i} {u : Pm i} (h : (show Sm i from (w, u)) ∈ (Sm i).grading p) : w.1 ∈ Gr Q (p + 1) ∧ u.1 ∈ Gr Q p := by
  rw [cone_grading] at h; exact h

/-- **`β(x)` exists**: for `x` with BX there is a closed map `S_i → M J` with the values `(w, u) ↦ x w + dx u` -/
theorem bet_ex {x : M} (hx : BX i M x) : ∃ b : Cl (Sm i) (GM (JI i) M), IsBet i M x b := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have h0 : M.differential x ∈ M.grading 0 := M.isCurvedDGRightModule.isHomogeneous.map_mem (x := x) hx1
  obtain ⟨b, hb⟩ := mkCl (i := i) (L := Sm i) (F := M) (two x (M.differential x)) (fun ⟨w, u⟩ => Submodule.add_mem _ (UJ_mk _ M w.2.2 x) (Submodule.smul_mem _ _ hx3))
    (fun p ⟨w, u⟩ h => Submodule.add_mem _ (act_mem M (by ring) (Sm_gr h).1 hx1) (act_mem M (add_zero p) (Sm_gr h).2 h0)) fun ⟨w, u⟩ => by
      rw [Sm_d]
      show M.differential (op w.1 • x + op u.1 • M.differential x) = op (-dG Q w.1) • x + op ((closedHom (incl i) w).1 + dG Q u.1) • M.differential x
      rw [incl_apply, map_add, M.isCurvedDGRightModule.leibniz hx1, M.isCurvedDGRightModule.leibniz h0, sq0, smul_zero, zero_add, Int.negOnePow_zero, one_smul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
        MulOpposite.op_neg, neg_smul, MulOpposite.op_add, add_smul]
      abel
  exact ⟨b, fun w u => hb (w, u)⟩

end Beta

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Beta

variable {i : Q} {M : Mdl (gam Q)}

theorem x0_act (w : Im i) : ((0, ⟨w.1, w.2.1⟩) : Im i × Pm i) = op w.1 • ((0, eP i) : Im i × Pm i) := Prod.ext (smul_zero _).symm (Subtype.ext w.2.1.symm)

theorem Sm_d0 (w : Im i) : (Sm i).differential ((w, 0) : Im i × Pm i) = ((-(Im i).differential w, ⟨w.1, w.2.1⟩) : Im i × Pm i) := by
  rw [Sm_d, map_zero, add_zero]
  exact Prod.ext rfl (Subtype.ext (incl_apply i w))

theorem x0_mem (i : Q) : x0 i ∈ (Sm i).grading 0 := by rw [cone_grading]; exact ⟨Submodule.zero_mem _, ei_mem i⟩

theorem x0_e (i : Q) : op (ei i) • x0 i = x0 i := Prod.ext (smul_zero _) (eP_act i (eP i))

/-- if `x = a + dy` with `a ∈ M J`, then `β(x)` is the boundary of `(w, u) ↦ y w + a u` (for the homogeneous parts of `a` and `y`) -/
theorem bet_null {x : M} (hx : BX i M x) {b : Cl (Sm i) (GM (JI i) M)} (hb : IsBet i M x b) {a : M} (ha : a ∈ UJ (JI i) M) {y : M} (h : x = a + M.differential y) : Hm b = 0 := by
  obtain ⟨hx1, hx2, -⟩ := hx
  have h1 : x = op (ei i) • dec M (-1) a + M.differential (op (ei i) • dec M (-2) y) := by
    have h2 : dec M (-1) x = x := DirectSum.decompose_of_mem_same _ hx1
    have h3 : M.differential (dec M (-2) y) = dec M (-1) (M.differential y) := dec_d M (-2) y
    rw [M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), h3, ← smul_add, ← dec_add, ← h, h2, hx2]
  have ha1 : op (ei i) • dec M (-1) a ∈ M.grading (-1) := act_mem M (zero_add _) (ei_mem i) (SetLike.coe_mem _)
  have ha2 : op (ei i) • dec M (-1) a ∈ UJ (JI i) M := Submodule.smul_mem _ _ (UJ_dec _ M _ ha)
  have hy1 : op (ei i) • dec M (-2) y ∈ M.grading (-2) := act_mem M (zero_add _) (ei_mem i) (SetLike.coe_mem _)
  generalize op (ei i) • dec M (-1) a = a' at h1 ha1 ha2
  generalize op (ei i) • dec M (-2) y = y' at h1 hy1
  obtain ⟨K, hK⟩ := mkCm (i := i) (L := Sm i) (F := M) (two y' a') (fun ⟨w, u⟩ => Submodule.add_mem _ (UJ_mk _ M w.2.2 y') (Submodule.smul_mem _ _ ha2))
    fun p ⟨w, u⟩ h => Submodule.add_mem _ (act_mem M (by ring) (Sm_gr h).1 hy1) (act_mem M rfl (Sm_gr h).2 ha1)
  refine (hm_zero_iff _).2 ⟨K, fun ⟨w, u⟩ => Subtype.ext ((hb w u).trans ?_)⟩
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg M.differential (hK ((w, u) : Im i × Pm i))) (hK ((Sm i).differential ((w, u) : Im i × Pm i)))).symm
  rw [Sm_d]
  show _ = M.differential (op w.1 • y' + op u.1 • a') + (op (-dG Q w.1) • y' + op ((closedHom (incl i) w).1 + dG Q u.1) • a')
  rw [incl_apply, map_add, M.isCurvedDGRightModule.leibniz hy1, M.isCurvedDGRightModule.leibniz ha1, h1, map_add, sq0, add_zero, show (-1 : ℤ).negOnePow = -1 by simp, show (-2 : ℤ).negOnePow = 1 from Int.negOnePow_even _ (by decide),
    Units.neg_smul, one_smul, one_smul, MulOpposite.op_neg, neg_smul, MulOpposite.op_add, add_smul, smul_add]
  abel

/-- if `β(x)` is homotopic to 0, then `x ∈ M J + dM`, from the bijectivity on `P_i` for `M[-1]` -/
theorem bet_sub (hM : KeyAt i i (M.shift (-1))) {x : M} (hx : BX i M x) {b : Cl (Sm i) (GM (JI i) M)} (hb : IsBet i M x b) (h : Hm b = 0) : ∃ a ∈ UJ (JI i) M, ∃ y, x = a + M.differential y := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨k, hk⟩ := (hm_zero_iff _).1 h
  have hk' (z : Sm i) : (closedHom b z).1 = M.differential (k.1 z).1 + (k.1 ((Sm i).differential z)).1 := congrArg Subtype.val (hk z)
  let a : GM (JI i) M := k.1 (x0 i)
  have ha1 : a.1 ∈ M.grading (0 + -1) := dgRightModuleCochains.map_mem k (x0_mem i)
  have ha2 : M.differential a.1 = M.differential x := by
    have h1 := hk' (x0 i)
    have h2 : (closedHom b (x0 i)).1 = op (0 : Gm Q) • x + op (ei i) • M.differential x := hb 0 (eP i)
    rw [x0_cyc, map_zero, h2, op0, zero_add, ← M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), hx2] at h1
    exact (h1.trans (add_zero _)).symm
  have ha3 : op (ei i) • a.1 = a.1 := congrArg Subtype.val ((map_smul k.1 (op (ei i)) (x0 i)).symm.trans (congrArg k.1 (x0_e i)))
  let k1 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] M := (UJ (JI i) M).subtype.comp (k.1.comp (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)))
  have hk1 (w : Im i) : op w.1 • (x - a.1) = M.differential (k1 w) - k1 ((Im i).differential w) := by
    have h1 := hk' ((w, 0) : Im i × Pm i)
    have h2 : (closedHom b ((w, 0) : Im i × Pm i)).1 = op w.1 • x + op (0 : Gm Q) • M.differential x := hb w 0
    have h3 : ((-(Im i).differential w, ⟨w.1, w.2.1⟩) : Im i × Pm i) = LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i) (-(Im i).differential w) + op w.1 • ((0, eP i) : Im i × Pm i) := by
      rw [← x0_act]; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have h4 : (k.1 ((Sm i).differential ((w, 0) : Im i × Pm i))).1 = -k1 ((Im i).differential w) + op w.1 • a.1 := by
      rw [Sm_d0, h3, ← map_neg k1]
      refine (congrArg Subtype.val (map_add k.1 (LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i) (-(Im i).differential w)) (op w.1 • ((0, eP i) : Im i × Pm i)))).trans ?_
      exact congrArg (fun t : GM (JI i) M => k1 (-(Im i).differential w) + t.1) (map_smul k.1 (op w.1) (x0 i))
    have h5 : op w.1 • x = M.differential (k1 w) + (-k1 ((Im i).differential w) + op w.1 • a.1) := by
      rw [h2, op0, add_zero, h4] at h1; exact h1
    rw [smul_sub, h5]; abel
  obtain ⟨K, hK⟩ := mkCm (i := i) (L := Im i) (F := M.shift (-1)) (-k1) (fun w => (UJ (JI i) M).neg_mem (k.1 _).2) fun p w hw => by
    rw [shift_grading]
    have h1 : (k.1 ((w, 0) : Im i × Pm i)).1 ∈ M.grading (p + -1 + -1) := dgRightModuleCochains.map_mem k (show (show Sm i from ((w, 0) : Im i × Pm i)) ∈ (Sm i).grading (p + -1) by
      rw [cone_grading, neg_add_cancel_right]; exact ⟨hw, Submodule.zero_mem _⟩)
    exact Submodule.neg_mem _ h1
  have hs (z : M) : (M.shift (-1)).differential z = -M.differential z := by
    rw [shift_differential_apply, show (-1 : ℤ).negOnePow = -1 by simp, Units.neg_smul, one_smul]
  obtain ⟨q, -, -, hq⟩ := ff_inj hM (m := x - a.1) (by rw [shift_grading]; exact Submodule.sub_mem _ (by rwa [zero_add]) ha1) ((hs _).trans (by rw [map_sub, ha2, sub_self, neg_zero]))
    (show op (ei i) • (x - a.1) = x - a.1 by rw [smul_sub, hx2, ha3]) K fun w => by
      rw [hK, hK]
      refine (hk1 w).trans (Eq.trans ?_ (congrArg (· + -k1 ((Im i).differential w)) (hs (-k1 w))).symm)
      rw [map_neg, neg_neg, sub_eq_add_neg]
  refine ⟨a.1, a.2, -(show M from q), ?_⟩
  have h6 : -M.differential (show M from q) = x - a.1 := (hs q).symm.trans hq
  rw [map_neg, h6]; abel

end Beta

/-- **BetKer, the text of the interface**: step 9 (a), the kernel, from the bijectivity on `P_i` -/
theorem betKer (i : Q) (M : Mdl (gam Q)) (hM : FFP i i (Hof M)) : BetKer i M := fun x hx => by
  obtain ⟨b, hb⟩ := bet_ex hx
  exact ⟨b, hb, bet_sub (hM (-1)) hx hb, fun ⟨_, ha, _, h⟩ => bet_null hx hb ha h⟩

theorem bet_ker (i : Q) (M : Mdl (gam Q)) (hM : FFP i i (Hof M)) : BetKer i M := betKer i M hM

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the inclusion `w ↦ (w, 0)` of `I_i` in `S_i` -/
noncomputable def jS (i : Q) : Im i →ₗ[(Gm Q)ᵐᵒᵖ] Sm i := LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)

/-- the projection `(w, u) ↦ w` -/
noncomputable def pS (i : Q) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Im i := LinearMap.fst (Gm Q)ᵐᵒᵖ (Im i) (Pm i)

theorem pS_apply (i : Q) (w : Im i) (u : Pm i) : pS i ((w, u) : Im i × Pm i) = w := rfl

theorem x0_actP (i : Q) (x : Pm i) : op x.1 • x0 i = ((0, x) : Im i × Pm i) :=
  Prod.ext (smul_zero _) (eP_act i x)

/-- `(w, u) = (w, 0) + (0, e_i) u` -/
theorem jS_dec (i : Q) (w : Im i) (u : Pm i) : (((w, u) : Im i × Pm i) : Sm i) = jS i w + op u.1 • x0 i := by
  rw [x0_actP]
  exact Prod.ext (add_zero w).symm (zero_add u).symm

/-- `D(w, 0) = -(dw, 0) + (0, e_i) w` -/
theorem jS_d (i : Q) (w : Im i) : (Sm i).differential (jS i w) = -jS i ((Im i).differential w) + op w.1 • x0 i := by
  refine (Sm_d i w 0).trans ?_
  rw [x0_actP i ⟨w.1, w.2.1⟩]
  refine Prod.ext (add_zero _).symm ?_
  show closedHom (incl i) w + (Pm i).differential 0 = -(0 : Pm i) + ⟨w.1, w.2.1⟩
  rw [map_zero, add_zero, neg_zero, zero_add]
  exact Subtype.ext (incl_apply i w)

theorem jS_mem (i : Q) {p : ℤ} {w : Im i} (hw : w ∈ (Im i).grading p) : jS i w ∈ (Sm i).grading (p + -1) := by
  rw [cone_grading]
  exact ⟨by rw [show (p + -1 + 1 : ℤ) = p by ring]; exact hw, Submodule.zero_mem _⟩

theorem pS_mem (i : Q) {p : ℤ} {x : Sm i} (hx : x ∈ (Sm i).grading p) : pS i x ∈ (Im i).grading (p + 1) := by
  rw [cone_grading] at hx
  exact hx.1

theorem pS_d (i : Q) (x : Sm i) : pS i ((Sm i).differential x) = -(Im i).differential (pS i x) := congrArg Prod.fst (cone_differential_apply (incl i) x)

/-- **BetOnto**, step 9 (a) of the route, from the existence of the maps `b` -/
theorem bet_onto_of {i : Q} {M : Mdl (gam Q)} (hb : ∀ x : M, BX i M x → ∃ b : Cl (Sm i) (GM (JI i) M), IsBet i M x b) (hF : FFP i i (Hof M)) : BetOnto i M := by
  intro g
  obtain ⟨g, rfl⟩ := rep (M := Sm i) (N := GM (JI i) M) g
  have hs (n : ℤ) (y : M) : (M.shift n).differential y = n.negOnePow • M.differential y := shift_differential_apply M n y
  have hs0 (y : M) : (M.shift 0).differential y = M.differential y := by rw [hs, Int.negOnePow_zero, one_smul]
  have hs1 (y : M) : (M.shift (-1)).differential y = -M.differential y := by rw [hs, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
  let y0 : M := (closedHom g (x0 i)).1
  let g1 : Im i →ₗ[(Gm Q)ᵐᵒᵖ] M := (UJ (JI i) M).subtype.comp ((closedHom g).comp (jS i))
  have hg1 (w : Im i) : g1 w = (closedHom g (jS i w)).1 := rfl
  have hy0 : y0 ∈ M.grading 0 := closedHom_mem g (x0_mem i)
  have hy0d' : (GM (JI i) M).differential (closedHom g (x0 i)) = 0 := (differential_closedHom g (x0 i)).trans (by rw [x0_cyc, map_zero])
  have hy0d : M.differential y0 = 0 := congrArg Subtype.val hy0d'
  have hy0e : op (ei i) • y0 = y0 := congrArg Subtype.val ((map_smul (closedHom g) (op (ei i)) (x0 i)).symm.trans (congrArg (closedHom g) (x0_actP i (eP i))))
  have hg1d (w : Im i) : M.differential (g1 w) = -g1 ((Im i).differential w) + op w.1 • y0 := by
    refine (congrArg Subtype.val (differential_closedHom g (jS i w))).trans ?_
    rw [jS_d, map_add, map_neg, map_smul]; rfl
  have hg1m (p : ℤ) (w : Im i) (hw : w ∈ (Im i).grading p) : g1 w ∈ M.grading (p + -1) := closedHom_mem g (jS_mem i hw)
  obtain ⟨k1, hk1⟩ := mkCm (i := i) (L := Im i) (F := M.shift 0) g1 (fun w => (closedHom g (jS i w)).2) (fun p w hw => by rw [shift_grading, add_zero]; exact hg1m p w hw)
  obtain ⟨z, hz, hze, hzd⟩ : ∃ z : M, z ∈ (M.shift 0).grading (-1) ∧ op (ei i) • z = z ∧ (M.shift 0).differential z = y0 := ff_inj (F := M.shift 0) (hF 0) (m := y0) (by rw [shift_grading]; exact hy0) (by rw [hs0]; exact hy0d) hy0e k1 fun w => by
    rw [hk1, hk1, hs0, hg1d]; abel
  rw [shift_grading, add_zero] at hz
  rw [hs0] at hzd
  let μ : Im i →ₗ[(Gm Q)ᵐᵒᵖ] M :=
    { toFun := fun x => op x.1 • z
      map_add' := fun x y => by
        show op (x.1 + y.1) • z = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x => by
        show op (x.1 * c.unop) • z = c • op x.1 • z
        rw [op_mul, op_unop, mul_smul] }
  have hμ (w : Im i) : μ w = op w.1 • z := rfl
  have hμd (w : Im i) : M.differential (μ w) = op w.1 • y0 - μ ((Im i).differential w) := by
    rw [hμ, hμ, M.isCurvedDGRightModule.leibniz hz, hzd, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg]; rfl
  obtain ⟨g2, hg2⟩ := mkCl (i := i) (L := Im i) (F := M.shift (-1)) (g1 - μ) (fun w => Submodule.sub_mem _ (closedHom g (jS i w)).2 (UJ_mk (JI i) M ((mem_JI i w.1).2 w.2.2) z))
    (fun p w hw => by rw [shift_grading]; exact Submodule.sub_mem _ (hg1m p w hw) (act_mem M rfl (show w.1 ∈ Gr Q p from hw) hz))
    (fun w => by
      rw [hs1, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hg1d, hμd]; abel)
  obtain ⟨m, hm, hme, hmd, k, hk⟩ : ∃ m : M, m ∈ (M.shift (-1)).grading 0 ∧ op (ei i) • m = m ∧ (M.shift (-1)).differential m = 0 ∧ ∃ k : Cm (Im i) (GM (JI i) (M.shift (-1))),
      ∀ w : Im i, (closedHom g2 w).1 = op w.1 • (show M.shift (-1) from m) + ((M.shift (-1)).differential (k.1 w).1 + (k.1 ((Im i).differential w)).1) := ff_surj (F := M.shift (-1)) (hF (-1)) g2
  rw [shift_grading, zero_add] at hm
  rw [hs1, neg_eq_zero] at hmd
  have hk' (w : Im i) : g1 w - op w.1 • z = op w.1 • m + (-M.differential (show M from (k.1 w).1) + (show M from (k.1 ((Im i).differential w)).1)) := by
    have := (hg2 w).symm.trans (hk w)
    rw [hs1] at this
    exact this
  have hxd : M.differential (z + m) = y0 := by rw [map_add, hzd, hmd, add_zero]
  have hx : BX i M (z + m) := ⟨Submodule.add_mem _ hz hm, by rw [smul_add]; exact congrArg₂ (· + ·) hze hme, by rw [hxd]; exact (closedHom g (x0 i)).2⟩
  obtain ⟨b, hb⟩ := hb _ hx
  refine ⟨z + m, b, hx, hb, (quotient_map_eq_iff_exists_homotopy _ _).2 ?_⟩
  obtain ⟨K, hK⟩ := mkCm (i := i) (L := Sm i) (F := M) ((UJ (JI i) M).subtype.comp ((show Im i →ₗ[(Gm Q)ᵐᵒᵖ] UJ (JI i) M from k.1).comp (pS i))) (fun x => (k.1 (pS i x)).2) (fun p x hx => by
    have h1 : (k.1 (pS i x)).1 ∈ (M.shift (-1)).grading (p + 1 + -1) := dgRightModuleCochains.map_mem k (pS_mem i hx)
    rw [shift_grading, show (p + 1 + -1 + -1 : ℤ) = p + -1 by ring] at h1
    exact h1)
  have hK' (x : Sm i) : (K.1 x).1 = (k.1 (pS i x)).1 := hK x
  refine ⟨K, fun x => Subtype.ext ?_⟩
  obtain ⟨w, u⟩ := x
  have h1 : (closedHom g ((w, u) : Im i × Pm i)).1 = g1 w + op u.1 • y0 := by
    refine (congrArg (fun t : Sm i => (closedHom g t).1) (jS_dec i w u)).trans ?_
    show (closedHom g (jS i w + op u.1 • x0 i)).1 = _
    rw [map_add, map_smul]; rfl
  have h2 : (K.1 ((Sm i).differential ((w, u) : Im i × Pm i))).1 = -(k.1 ((Im i).differential w)).1 := by
    rw [hK', pS_d, pS_apply, map_neg]; rfl
  show (closedHom b ((w, u) : Im i × Pm i)).1 - (closedHom g ((w, u) : Im i × Pm i)).1 = M.differential (K.1 ((w, u) : Im i × Pm i)).1 + (K.1 ((Sm i).differential ((w, u) : Im i × Pm i))).1
  rw [h2, hK', pS_apply, hb w u, h1, hxd, smul_add, sub_eq_iff_eq_add.1 (hk' w)]
  abel

theorem bet_onto (i : Q) (M : Mdl (gam Q)) (hF : FFP i i (Hof M)) : BetOnto i M := bet_onto_of (fun _ hx => bet_ex hx) hF

variable (Q) in
theorem unitProof_BASIS : BASIS Q := fun i _ M hF => ⟨bet_onto i M hF, bet_ker i M hF⟩

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW.ST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST DN STAB6

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem JI_unit (i : Q) (a : Gm Q) : ∃ c : ℂ, a - algebraMap ℂ (Gm Q) c ∈ (JI i).J :=
  ⟨eps i a, by rw [mem_JI, map_sub, AlgHom.commutes]; exact sub_self _⟩

/-- step 2, `j ≠ i`: `G P_j = P_j` -/
theorem UJ_P_ne {i j : Q} (hij : i ≠ j) (x : Pm j) : x ∈ UJ (JI i) (Pm j) := by
  have h1 := UJ_mk (h := gam Q) (JI i) (Pm j) (a := x.1) ?_ ⟨ei j, ei_mul j⟩
  · have e : op x.1 • (⟨ei j, ei_mul j⟩ : Pm j) = x := Subtype.ext x.2
    exact e ▸ h1
  · rw [mem_JI, ← show ei j * x.1 = x.1 from x.2, map_mul, eps_ne hij, zero_mul]

/-- step 2, `j = i`: `G P_i = I_i` -/
theorem UJ_P_eq (i : Q) (x : Pm i) : x ∈ UJ (JI i) (Pm i) ↔ eps i x.1 = 0 := by
  constructor
  · intro hx
    refine UJ_ind (h := gam Q) (JI i) (Pm i) (p := fun y => eps i y.1 = 0) ?_ (map_zero _) ?_ hx
    · intro a ha y
      show eps i (y.1 * a) = 0
      rw [map_mul, (mem_JI i a).1 ha, mul_zero]
    · intro y z hy hz
      show eps i (y.1 + z.1) = 0
      rw [map_add, hy, hz, add_zero]
  · intro hx
    have h1 := UJ_mk (h := gam Q) (JI i) (Pm i) (a := x.1) hx ⟨ei i, ei_mul i⟩
    have e : op x.1 • (⟨ei i, ei_mul i⟩ : Pm i) = x := Subtype.ext x.2
    exact e ▸ h1

/-- **step 2**: `G P_j` is K-projective -/
theorem kproj_GP (i j : Q) : KProj (gam Q) (Hof (GM (h := gam Q) (JI i) (Pm j))) := by
  by_cases hij : i = j
  · subst hij
    let f : Cl (Im i) (GM (h := gam Q) (JI i) (Pm i)) := closedHomOf (M := Im i) (N := GM (h := gam Q) (JI i) (Pm i))
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, (UJ_P_eq i _).2 x.2.2⟩, map_add' := fun x y => rfl, map_smul' := fun c x => rfl } (fun p x hx => hx) fun x => rfl
    have hf : ∀ x, closedHom f x = ⟨⟨x.1, x.2.1⟩, (UJ_P_eq i _).2 x.2.2⟩ := fun x => LinearMap.congr_fun (closedHom_closedHomOf (M := Im i) (N := GM (h := gam Q) (JI i) (Pm i)) _ _ _) x
    have := iso_of_bij f ⟨fun x y e => Subtype.ext (by rw [hf, hf] at e; exact congrArg (fun t => t.1.1) e), fun y => ⟨⟨y.1.1, y.1.2, (UJ_P_eq i _).1 y.2⟩, hf _⟩⟩
      fun p x hx => by rw [hf] at hx; exact hx
    exact (KProj (gam Q)).prop_of_iso (asIso (Hm f)) (kproj_I i)
  · have := iso_of_bij (Gi (h := gam Q) (JI i) (Pm j)) ⟨fun x y e => Subtype.ext (by rw [Gi_apply, Gi_apply] at e; exact e), fun y => ⟨⟨y, UJ_P_ne hij y⟩, Gi_apply _ _ _⟩⟩
      fun p x hx => by rw [Gi_apply] at hx; exact hx
    exact (KProj (gam Q)).prop_of_iso (asIso (Hm (Gi (h := gam Q) (JI i) (Pm j)))).symm (kproj_P j)

/-- the generators of `S_k`: `(0, e_k)` and `(e_k e, 0)` for the arrows `e` -/
noncomputable def gS (k : Q) : Option (Σ j l : GinzburgQuiver Q, j ⟶ l) → Sm k
  | none => x0 k
  | some e => ((xe k e.2.2, 0) : Im k × Pm k)

/-- `S_k = W + S_k J` with `W` spanned by the generators -/
theorem good_S (i k : Q) (y : Sm k) : ∃ w ∈ Submodule.span ℂ (Set.range (gS k)), y - w ∈ UJ (h := gam Q) (JI i) (Sm k) := by
  let U := Gd (h := gam Q) (JI i) (JI_unit i) (Sm k) (Submodule.span ℂ (Set.range (gS k)))
  have hg : ∀ o, gS k o ∈ U := fun o => ⟨gS k o, Submodule.subset_span ⟨o, rfl⟩, by rw [sub_self]; exact zero_mem _⟩
  show y ∈ U
  let L : IU k →ₗ[(Gm Q)ᵐᵒᵖ] Sm k := { toFun := fun w => ((w, 0) : Im k × Pm k), map_add' := fun x y => Prod.ext rfl (add_zero (0 : Pm k)).symm, map_smul' := fun c x => Prod.ext rfl (smul_zero (A := Pm k) c).symm }
  have h1 : ∀ w : IU k, L w ∈ U := fun w => by
    have := I_ext k (U.mkQ.comp L) (T := Ar Q) (by
      rintro _ ⟨j, l, e, rfl⟩
      exact ⟨ei_mul_mem k (eps_arrow k e), (Submodule.Quotient.mk_eq_zero U).2 (hg (some ⟨j, l, e⟩))⟩) w (IU_le k w.2)
    exact (Submodule.Quotient.mk_eq_zero U).1 this
  obtain ⟨w, u⟩ := y
  have h2 : op u.1 • x0 k ∈ U := Submodule.smul_mem _ _ (hg none)
  have e : (((w, u) : Im k × Pm k) : Sm k) = L w + op u.1 • x0 k := by
    refine Prod.ext ?_ ?_
    · show w = w + op u.1 • (0 : Im k)
      rw [smul_zero, add_zero]
    · have e1 : op u.1 • (⟨ei k, ei_mul k⟩ : Pm k) = u := Subtype.ext u.2
      exact ((zero_add (M := Pm k) _).trans e1).symm
  exact e ▸ add_mem (h1 w) h2

/-- the Ginzburg quiver has finitely many arrows -/
theorem fin_arrows : Finite (Σ j l : GinzburgQuiver Q, j ⟶ l) := by
  let F : (Σ j l : Q, (j ⟶ l) ⊕ (l ⟶ j)) ⊕ Q → Σ j l : GinzburgQuiver Q, j ⟶ l
    | .inl ⟨j, l, a⟩ => ⟨j, l, GinzburgHom.double a⟩
    | .inr v => ⟨v, v, GinzburgHom.loop v⟩
  refine Finite.of_surjective F ?_
  rintro ⟨j, l, e⟩
  change GinzburgHom Q j l at e
  cases e with
  | double a => exact ⟨.inl ⟨j, l, a⟩, rfl⟩
  | loop => exact ⟨.inr j, rfl⟩

/-- **step 6, `S_k`**: `H(G S_k)` is finite-dimensional -/
theorem fin_GS (i k : Q) : FinCoh (gam Q) (Hof (GM (h := gam Q) (JI i) (Sm k))) := by
  classical
  have := fin_arrows (Q := Q)
  exact fin_GM (JI i) (Submodule.fg_span (Set.finite_range (gS k))) (good_S i k) (fin_of_isSm (isSm_Sm k))

/-- the preimage of a triangulated class under a triangulated functor is triangulated -/
theorem inv_tri {C D : Type 1} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category.{0} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] : (P.inverseImage F).IsTriangulated where
  toIsTriangulatedClosed₂ := .mk' fun T hT h1 h3 => P.ext_of_isTriangulatedClosed₂ _ (F.map_distinguished T hT) h1 h3

/-- **STEP 6.** `G` keeps `D`. -/
theorem stab_all (hG : GENS Q) (hC : CELLS Q) (hT : ∀ i : Q, ∃ _ : (GI i).CommShift ℤ, (GI i).IsTriangulated) (i : Q) (E : DQ Q) :
    (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj E.obj) := by
  obtain ⟨h1, h2⟩ := hT i
  exact ⟨hG ((FinCoh (gam Q)).inverseImage (GI i)) inferInstance (inv_tri (GI i) _) (fun k => fin_GS i k) E,
    hG ((KProj (gam Q)).inverseImage (GI i)) inferInstance (inv_tri (GI i) _) (hC _ inferInstance (inv_tri (GI i) _) fun k => kproj_GP i k) E⟩

/-- the Prop `STAB` of the interface -/
theorem stab (hG : GENS Q) (hC : CELLS Q) (hT : ∀ i : Q, ∃ _ : (GI i).CommShift ℤ, (GI i).IsTriangulated) : STAB Q := fun i _ E => stab_all hG hC hT i E

end Quiver

end SIMPLESN.TW.ST

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti VIII10C.DG SIMPLES KTWIST FFDEV DN TWIST

section Quiver

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 7, first devissage: `G` is bijective on the maps `P_j → F[n]` for each `F` in `D` and each node `j` -/
theorem ffp_all (hK : KEYS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) (j : Q) (F : DQ Q) : FFP i j F.obj :=
  hG (tgtP (GI i) (Hof (Pm j))) inferInstance inferInstance (fun k => hK i hi j k) F

/-- step 7 with all shifts: `G` is bijective on the maps `E → F[n]` for `E`, `F` in `D` -/
theorem ffd_shift (hK : KEYS Q) (hC : CELLS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) (E F : DQ Q) (n : ℤ) : Function.Bijective fun f : E.obj ⟶ F.obj⟦n⟧ => (GI i).map f :=
  devissage (Φ := GI i) (A := fun X => ∃ j, X = Hof (Pm j)) (B := fun Y => ∃ k, Y = Hof (Sm k)) (by rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩; exact hK i hi j k)
    (fun P h1 h2 h3 => hG P h1 h2 (hC P h1 h2 fun j => h3 _ ⟨j, rfl⟩) E) (fun P h1 h2 h3 => hG P h1 h2 (fun k => h3 _ ⟨k, rfl⟩) F) n

/-- **STEP 7: `G_i` is fully faithful on `D`**, for a node `i` without loop -/
theorem ffd (hK : KEYS Q) (hC : CELLS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) : FFD i := fun E F =>
  bj_iso (Φ := GI i) (Iso.refl _) ((shiftFunctorZero (Ho (gam Q)) ℤ).app F.obj) (ffd_shift hK hC hG i hi E F 0)

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW.TG

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES TWIST DN TWGEN

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- `Q` has no oriented circle -/
def NOC : Prop := ∀ (i : Q) (p : Quiver.Path i i), p.length = 0

/-- step 1 as a named hypothesis: `G = (M ↦ M J)` is a triangulated functor of the homotopy category -/
def TRI (i : Q) : Prop := ∃ _ : (GI i).CommShift ℤ, (GI i).IsTriangulated

/-- `z e_j` is a boundary for each cocycle `z` of `M` and each node `j` that is not in `T` -/
def Bd (T : Set Q) (M : Mdl (gam Q)) : Prop := ∀ j ∉ T, ∀ z : M, M.differential z = 0 → ∃ y, M.differential y = op (ei j) • z

variable (Q) in
/-- **Step 5, GEN**, with a set `T` of nodes: a class of objects of `D` that is closed under shifts, isomorphisms and cones, has 0 and has the `S_j`, `j ∈ T`, has each `E` in `D` such that `z e_j` is a
boundary for each cocycle `z` of `E` and each `j` not in `T`. -/
def GENT : Prop := ∀ (T : Set Q) (C : ObjectProperty (DQ Q)), C.IsClosedUnderIsomorphisms → C.IsTriangulated → (∀ j ∈ T, C (So Q j)) → ∀ E : DQ Q, Bd T E.obj.obj → C E

end SIMPLESN.TW.TG

end

section

namespace SIMPLESN.TW.TG

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES TWIST DN TWGEN

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem Bd_cone {T : Set Q} {E S : Mdl (gam Q)} (g : Cl E S) (hE : Bd T E) (hS : Bd T S) : Bd T (cone g) := by
  rintro k hk ⟨z, s⟩ hzs
  have h0 := (cone_differential_apply g (z, s)).symm.trans hzs
  have hz : E.differential z = 0 := by simpa using congrArg Prod.fst h0
  have hs : closedHom g z + S.differential s = 0 := congrArg Prod.snd h0
  obtain ⟨z', hz'⟩ := hE k hk z hz
  have ei2 (M : Mdl (gam Q)) (x : M) : op (ei k) • op (ei k) • x = op (ei k) • x := by rw [← mul_smul, ← op_mul, ei_mul]
  obtain ⟨y, hy⟩ := hS k hk (op (ei k) • s + closedHom g (op (ei k) • z')) (by
    rw [map_add, d_op, differential_closedHom, d_op, hz', ei2, map_smul, ← smul_add, add_comm, hs, smul_zero])
  refine ⟨((-(op (ei k) • z'), y) : E × S), (cone_differential_apply g (-(op (ei k) • z'), y)).trans (Prod.ext ?_ ?_)⟩
  · show -E.differential (-(op (ei k) • z')) = op (ei k) • z
    rw [map_neg, neg_neg, d_op, hz', ei2]
  · show closedHom g (-(op (ei k) • z')) + S.differential y = op (ei k) • s
    rw [hy, map_neg, smul_add, ei2, map_smul, ei2]; abel

/-- `S_i` satisfies the condition for each set `T` with `i ∈ T` -/
theorem Bd_Sm {T : Set Q} {i : Q} (hi : i ∈ T) : Bd T (Sm i) := by
  intro k hk z hz
  obtain ⟨c, y, hy⟩ := Sm_line i hz
  refine ⟨op (ei k) • y, ?_⟩
  have h1 : op (ei k) • x0 i = 0 := by
    refine Prod.ext (smul_zero _) (Subtype.ext ?_)
    show ei i * ei k = 0
    exact ei_ne fun h => hk (h ▸ hi)
  rw [d_op, hy, smul_add, smul_comm (op (ei k)) c (x0 i), h1, smul_zero, zero_add]

theorem Bd_shift {T : Set Q} {E : Mdl (gam Q)} (hE : Bd T E) (n : ℤ) : Bd T (E.shift n) := by
  intro k hk z hz
  obtain ⟨y, hy⟩ := hE k hk z (cyc_shift E n z hz)
  obtain ⟨y', hy'⟩ := bnd_shift E n y
  exact ⟨y', hy'.trans hy⟩

theorem gent_step (hQ : NOC Q) {T : Set Q} {C : ObjectProperty (DQ Q)} [C.IsTriangulated] [C.IsClosedUnderIsomorphisms] (h0 : ∀ i ∈ T, C (So Q i)) (m : ℕ)
    (ih : ∀ m' < m, ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m' → Bd T M → C (ofM M m1 m2))
    {E : Mdl (gam Q)} (e1 : FinCoh (gam Q) (Hof E)) (e2 : KProj (gam Q) (Hof E)) (hE0 : Module.finrank ℂ (Coh E) = m) (hB : Bd T E) {z : E} (hEz : z ∈ E.grading 0) (hEd : E.differential z = 0)
    (hEn : ∀ y, E.differential y ≠ z) (hEt : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) : C (ofM E e1 e2) := by
  classical
  have : Module.Finite ℂ (Coh E) := e1
  obtain ⟨i, ⟨z0, hz0, hdz0, hz0n⟩, hi⟩ := exists_sink hQ (U := {i | ∃ z ∈ E.grading 0, E.differential z = 0 ∧ ∀ y, E.differential y ≠ op (ei i) • z}) (by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hc
    have h2 : ∀ j, ∃ y, E.differential y = op (ei j) • z := fun j => by
      have := hc j
      by_contra h3
      push Not at h3
      exact this ⟨z, hEz, hEd, h3⟩
    choose y hy using h2
    refine hEn (∑ j, y j) ?_
    rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, ← Finset.sum_smul, ← Finset.op_sum, ← sum_ei, op_one, one_smul])
  have hiT : i ∈ T := by
    by_contra hc
    obtain ⟨y, hy⟩ := hB i hc z0 hdz0
    exact hz0n y hy
  obtain ⟨g, hg⟩ := map_simple i e2 hEt hz0 hdz0 hz0n (fun k b z hz hdz => by
    by_contra h3
    push Not at h3
    exact hi k b ⟨z, hz, hdz, h3⟩)
  obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g z0) (by rw [differential_closedHom, hdz0, map_zero])
  have hc : c' ≠ 0 := by
    rintro rfl
    exact hg y' (by rw [hy', zero_smul, zero_add])
  obtain ⟨-, hlt⟩ := cone_lt g hdz0 hg (fun s hs => by
    obtain ⟨c, y, hy⟩ := Sm_line i hs
    refine ⟨c / c', y - (c / c') • y', ?_⟩
    rw [hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]; abel)
  exact cl_cone1 g e1 e2 (fin_of_isSm (isSm_Sm i)) (kproj_S i) (h0 i hiT) (ih _ (hE0 ▸ hlt) (cone g) (cone_fin g e1 (fin_of_isSm (isSm_Sm i))) (kproj_cone g e2 (kproj_S i)) rfl (Bd_cone g hB (Bd_Sm hiT)))

theorem gent_aux (hQ : NOC Q) {T : Set Q} {C : ObjectProperty (DQ Q)} [C.IsTriangulated] [C.IsClosedUnderIsomorphisms] (h0 : ∀ i ∈ T, C (So Q i)) (m : ℕ) :
    ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m → Bd T M → C (ofM M m1 m2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M m1 m2 hm hB
    have : Module.Finite ℂ (Coh M) := m1
    by_cases h1 : Module.finrank ℂ (Coh M) = 0
    · exact C.prop_of_isZero (dq_zero (X := ofM M m1 m2) (isZero_of m2 (acyclic_of_finrank h1)))
    obtain ⟨n, ⟨z, hz, hdz, hzn⟩, htop⟩ := exists_top M m1 h1
    refine (cl_shift (C := C) m1 m2 n).1 ?_
    refine gent_step hQ h0 m ih (E := M.shift n) (z := z) (fin_shift m1 n) (kproj_shift m2 n) ((finrank_shift M n).trans hm) (Bd_shift hB n) ?_ ?_ ?_ ?_
    · rw [shift_grading, zero_add]; exact hz
    · exact (shift_differential_apply M n z).trans (by rw [hdz, smul_zero])
    · exact fun y hy => hzn (((n.negOnePow : ℤˣ) : ℤ) • y) ((sgn M n y).symm.trans hy)
    · intro p hp z hz hdz
      rw [shift_grading] at hz
      obtain ⟨y, hy⟩ := htop (p + n) (by omega) z hz (cyc_shift M n z hdz)
      obtain ⟨y', hy'⟩ := bnd_shift M n y
      exact ⟨y', hy'.trans hy⟩

/-- **(GEN)** with a set `T` of nodes -/
theorem gent (hQ : NOC Q) : GENT Q := fun T C hC1 hC2 h0 E hB =>
  gent_aux hQ h0 _ E.obj.obj E.property.1 E.property.2 rfl hB

/-- **(GEN)** for a class of objects of the homotopy category -/
theorem gens (hQ : NOC Q) : GENS Q := fun P hP1 hP2 h0 E =>
  gent hQ Set.univ (P.inverseImage (FinCoh (gam Q) ⊓ KProj (gam Q)).ι) inferInstance inferInstance (fun j _ => h0 j) E fun j hj => (hj (Set.mem_univ j)).elim

end SIMPLESN.TW.TG

end

section

namespace SIMPLESN.TW.TG

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES TWIST DN TWGEN

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the arrows of the Ginzburg quiver -/
abbrev Arr : Type := Σ j k : GinzburgQuiver Q, (j ⟶ k)

instance : Finite (Arr Q) := by
  refine Finite.of_surjective (α := (Σ i j : Q, (i ⟶ j) ⊕ (j ⟶ i)) ⊕ Q) (Sum.elim (fun x => ⟨x.1, x.2.1, GinzburgHom.double x.2.2⟩) fun v => ⟨v, v, GinzburgHom.loop v⟩) ?_
  exact fun
    | ⟨_, _, .double a⟩ => ⟨.inl ⟨_, _, a⟩, rfl⟩
    | ⟨_, _, .loop v⟩ => ⟨.inr v, rfl⟩

/-- the element of an arrow -/
noncomputable abbrev ar (c : Arr Q) : Gm Q := ofArrow c.2.2

/-- the degree of an arrow -/
abbrev dgr (c : Arr Q) : ℤ := dgN (Q := Q) c.2.2

theorem ar_mem (c : Arr Q) : ar c ∈ Gr Q (dgr c) := ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) c.2.2

/-- the right ideal of a set of arrows -/
noncomputable def VF (F : Set (Arr Q)) : Submodule (Gm Q)ᵐᵒᵖ (Gm Q) := Submodule.span _ (ar '' F)

theorem VF_mul {F : Set (Arr Q)} {c : Arr Q} (hc : c ∈ F) (b : Gm Q) : ar c * b ∈ VF F := Submodule.smul_mem _ (op b) (Submodule.subset_span ⟨c, hc, rfl⟩)

theorem VF_mul' {F : Set (Arr Q)} {x : Gm Q} (hx : x ∈ VF F) (b : Gm Q) : x * b ∈ VF F := Submodule.smul_mem _ (op b) hx

theorem VF_ind {F : Set (Arr Q)} {p : Gm Q → Prop} (h1 : ∀ c ∈ F, ∀ b, p (ar c * b)) (h0 : p 0) (h2 : ∀ x y, p x → p y → p (x + y)) {x : Gm Q} (hx : x ∈ VF F) : p x := by
  have : ∀ b, p (x * b) := by
    unfold VF at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨c, hc, rfl⟩ := hx; exact h1 c hc
    | zero => intro b; rwa [zero_mul]
    | add x y _ _ hx hy => intro b; rw [add_mul]; exact h2 _ _ (hx b) (hy b)
    | smul c x _ hx => intro b; show p (x * c.unop * b); rw [mul_assoc]; exact hx _
  simpa using this 1

theorem VF_mono {F G : Set (Arr Q)} (hFG : F ⊆ G) : VF F ≤ VF G := Submodule.span_mono (Set.image_mono hFG)

theorem VF_dec {F : Set (Arr Q)} (p : ℤ) (x : Gm Q) (hx : x ∈ VF F) : (DirectSum.decompose (Gr Q) x p : Gm Q) ∈ VF F := by
  refine VF_ind (p := fun x => (DirectSum.decompose (Gr Q) x p : Gm Q) ∈ VF F) (fun c hc b => ?_) ?_ (fun x y hx hy => ?_) hx
  · have h1 := DirectSum.coe_decompose_mul_add_of_left_mem (Gr Q) (j := p - dgr c) (b := b) (ar_mem c)
    rw [add_sub_cancel] at h1
    rw [h1]; exact VF_mul hc _
  · rw [DirectSum.decompose_zero]; exact Submodule.zero_mem _
  · rw [DirectSum.decompose_add]; exact Submodule.add_mem _ hx hy

theorem dG_mul {p : ℤ} {x : Gm Q} (hx : x ∈ Gr Q p) (y : Gm Q) : dG Q (x * y) = dG Q x * y + p.negOnePow • (x * dG Q y) := dG_mul0 hx y

theorem VF_d {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (x : Gm Q) (hx : x ∈ VF F) : dG Q x ∈ VF F := by
  refine VF_ind (p := fun x => dG Q x ∈ VF F) (fun c hc b => ?_) ?_ (fun x y hx hy => ?_) hx
  · rw [dG_mul (ar_mem c), Units.smul_def]
    exact Submodule.add_mem _ (VF_mul' (hF c hc) b) (zsmul_mem (VF_mul hc _) _)
  · rw [map_zero]; exact Submodule.zero_mem _
  · rw [map_add]; exact Submodule.add_mem _ hx hy

noncomputable abbrev Vm (F : Set (Arr Q)) (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) : Mdl (gam Q) := sub (reg (gam Q)) (VF F) (fun p x hx => VF_dec p x hx) fun x hx => VF_d hF x hx

theorem Vm_congr {F F' : Set (Arr Q)} (e : F = F') (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (hF' : ∀ c ∈ F', dG Q (ar c) ∈ VF F') : Vm F hF = Vm F' hF' := by
  subst e; rfl

open scoped Classical in
/-- the linear map `c x ↦ e_s x` (`s` the source of the arrow `c`), 0 on `c' x` for the other arrows -/
noncomputable def cut (c : Arr Q) : Gm Q →ₗ[ℂ] Gm Q := Kf (N := reg (gam Q)) fun j k e => if (⟨j, k, e⟩ : Arr Q) = c then ei (Q := Q) j else (0 : Gm Q)

theorem cut_self (c : Arr Q) (y : Gm Q) : cut c (ar c * y) = ei (Q := Q) c.1 * y := by
  classical
  refine (Kf_arrow (N := reg (gam Q)) _ c.2.2 y).trans ?_
  rw [ite_eq_left rfl]
  show ei (Q := Q) c.1 * (ei (Q := Q) c.1 * y) = _
  rw [← mul_assoc, ei_mul]

theorem cut_ne {c c' : Arr Q} (hc : c' ≠ c) (y : Gm Q) : cut c (ar c' * y) = 0 := by
  classical
  refine (Kf_arrow (N := reg (gam Q)) _ c'.2.2 y).trans ?_
  rw [ite_eq_right hc]
  exact zero_mul _

theorem cut_VF {F : Set (Arr Q)} {c : Arr Q} (hc : c ∉ F) {x : Gm Q} (hx : x ∈ VF F) : cut c x = 0 :=
  VF_ind (p := fun x => cut c x = 0) (fun c' hc' b => cut_ne (fun h => hc (by rwa [← h])) b) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) hx

section Cell

theorem dar_mem (c : Arr Q) : dG Q (ar c) ∈ Gr Q (dgr c + 1) := (reg (gam Q)).isCurvedDGRightModule.isHomogeneous.map_mem (x := ar c) (ar_mem c)

/-- the linear map `x ↦ dc x` -/
noncomputable def cL {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) : (Pm (Q := Q) c.1).shift (-(dgr c + 1)) →ₗ[(Gm Q)ᵐᵒᵖ] Vm F hF where
  toFun := fun x : PU (Q := Q) c.1 => (⟨dG Q (ar c) * x.1, VF_mul' hd _⟩ : VF F)
  map_add' := fun (x y : PU (Q := Q) c.1) => Subtype.ext (mul_add (dG Q (ar c)) x.1 y.1)
  map_smul' := fun a (x : PU (Q := Q) c.1) => Subtype.ext (mul_assoc (dG Q (ar c)) x.1 a.unop).symm

theorem cL_gr {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (p : ℤ) (x : (Pm (Q := Q) c.1).shift (-(dgr c + 1)))
    (hx : x ∈ ((Pm (Q := Q) c.1).shift (-(dgr c + 1))).grading p) : cL hF c hd x ∈ (Vm F hF).grading p := by
  rw [shift_grading] at hx
  have h2 := SetLike.mul_mem_graded (dar_mem c) (show (show PU (Q := Q) c.1 from x).1 ∈ Gr Q (p + -(dgr c + 1)) from hx)
  rw [show dgr c + 1 + (p + -(dgr c + 1)) = p by ring] at h2
  exact h2

theorem cL_d {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (x : (Pm (Q := Q) c.1).shift (-(dgr c + 1))) :
    (Vm F hF).differential (cL hF c hd x) = cL hF c hd (((Pm (Q := Q) c.1).shift (-(dgr c + 1))).differential x) := by
  refine Subtype.ext ?_
  rw [shift_differential_apply, Int.negOnePow_neg]
  obtain ⟨x, hx⟩ : PU (Q := Q) c.1 := x
  show dG Q (dG Q (ar c) * x) = dG Q (ar c) * ((dgr c + 1).negOnePow • dG Q x)
  rw [dG_mul (dar_mem c), dG_sq, zero_mul, zero_add, mul_smul_comm]

/-- the map `P_s[-|c|-1] → V`, `x ↦ dc x` -/
noncomputable def cφ {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) : Cl ((Pm (Q := Q) c.1).shift (-(dgr c + 1))) (Vm F hF) :=
  closedHomOf (M := (Pm (Q := Q) c.1).shift (-(dgr c + 1))) (N := Vm F hF) (cL hF c hd) (cL_gr hF c hd) (cL_d hF c hd)

theorem cφ_apply {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (x : PU (Q := Q) c.1) : (closedHom (cφ hF c hd) x : VF F).1 = dG Q (ar c) * x.1 :=
  congrArg (Subtype.val (p := (· ∈ VF F))) (LinearMap.congr_fun (closedHom_closedHomOf (M := (Pm (Q := Q) c.1).shift (-(dgr c + 1))) (N := Vm F hF) (cL hF c hd) (cL_gr hF c hd) (cL_d hF c hd)) x)

/-- the linear map `(x, y) ↦ c x + y` -/
noncomputable def cM (F : Set (Arr Q)) (c : Arr Q) : (PU (Q := Q) c.1 × VF F) →ₗ[(Gm Q)ᵐᵒᵖ] VF (insert c F) where
  toFun := fun x => ⟨ar c * x.1.1 + x.2.1, Submodule.add_mem _ (VF_mul (Set.mem_insert _ _) _) (VF_mono (Set.subset_insert _ _) x.2.2)⟩
  map_add' := fun x y => Subtype.ext (by
    show ar c * (x.1.1 + y.1.1) + (x.2.1 + y.2.1) = ar c * x.1.1 + x.2.1 + (ar c * y.1.1 + y.2.1)
    rw [mul_add]; abel)
  map_smul' := fun a x => Subtype.ext (by
    show ar c * (x.1.1 * a.unop) + x.2.1 * a.unop = (ar c * x.1.1 + x.2.1) * a.unop
    rw [add_mul, mul_assoc])

theorem cM_bij {F : Set (Arr Q)} {c : Arr Q} (hc : c ∉ F) : Function.Bijective (cM F c) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨x, y⟩ hxy
    have h1 : ar c * x.1 + y.1 = 0 := congrArg Subtype.val hxy
    have h2 : ei (Q := Q) c.1 * x.1 = 0 := by
      rw [← cut_self, eq_neg_of_add_eq_zero_left h1, map_neg, cut_VF hc y.2, neg_zero]
    have h3 : x.1 = 0 := (show ei (Q := Q) c.1 * x.1 = x.1 from x.2).symm.trans h2
    have h4 : y.1 = 0 := by rwa [h3, mul_zero, zero_add] at h1
    exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
  · rintro ⟨z, hz⟩
    suffices h : ∃ (x : PU (Q := Q) c.1) (y : VF F), ar c * x.1 + y.1 = z by
      obtain ⟨x, y, h⟩ := h; exact ⟨(x, y), Subtype.ext h⟩
    refine VF_ind (p := fun z => ∃ (x : PU (Q := Q) c.1) (y : VF F), ar c * x.1 + y.1 = z) (fun c' hc' b => ?_) ?_ ?_ hz
    · rcases Set.mem_insert_iff.1 hc' with h | hc'
      · refine ⟨⟨ei (Q := Q) c.1 * b, ?_⟩, 0, ?_⟩
        · show ei (Q := Q) c.1 * (ei (Q := Q) c.1 * b) = _
          rw [← mul_assoc, ei_mul]
        · show ar c * (ei (Q := Q) c.1 * b) + 0 = _
          rw [add_zero, ← mul_assoc, arrow_r, h]
      · refine ⟨0, ⟨_, VF_mul hc' b⟩, ?_⟩
        show ar c * 0 + _ = _
        rw [mul_zero, zero_add]
    · exact ⟨0, 0, by show ar c * 0 + 0 = _; rw [mul_zero, zero_add]⟩
    · rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
      exact ⟨x + x', y + y', by show ar c * (x.1 + x'.1) + (y.1 + y'.1) = _; rw [mul_add]; abel⟩

/-- the linear map `(x, y) ↦ c x + y` on the cone -/
noncomputable def cE {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (hc : c ∉ F) (hF' : ∀ c' ∈ insert c F, dG Q (ar c') ∈ VF (insert c F)) :
    cone (cφ hF c hd) ≃ₗ[(Gm Q)ᵐᵒᵖ] Vm (insert c F) hF' := LinearEquiv.ofBijective (cM F c) (cM_bij hc)

theorem cE_gr {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (hc : c ∉ F) (hF' : ∀ c' ∈ insert c F, dG Q (ar c') ∈ VF (insert c F)) (p : ℤ)
    (x : cone (cφ hF c hd)) (hx : x ∈ (cone (cφ hF c hd)).grading p) : cE hF c hd hc hF' x ∈ (Vm (insert c F) hF').grading p := by
  rw [cone_grading, shift_grading] at hx
  obtain ⟨x, y⟩ : PU (Q := Q) c.1 × VF F := x
  have h1 := SetLike.mul_mem_graded (ar_mem c) (show x.1 ∈ Gr Q (p + 1 + -(dgr c + 1)) from hx.1)
  rw [show dgr c + (p + 1 + -(dgr c + 1)) = p by ring] at h1
  exact Submodule.add_mem (Gr Q p) h1 (show y.1 ∈ Gr Q p from hx.2)

theorem cE_d {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (hc : c ∉ F) (hF' : ∀ c' ∈ insert c F, dG Q (ar c') ∈ VF (insert c F))
    (x : cone (cφ hF c hd)) : (Vm (insert c F) hF').differential (cE hF c hd hc hF' x) = cE hF c hd hc hF' ((cone (cφ hF c hd)).differential x) := by
  obtain ⟨x, y⟩ : PU (Q := Q) c.1 × VF F := x
  refine Eq.trans ?_ (congrArg (cE hF c hd hc hF') (cone_differential_apply (cφ hF c hd) (x, y))).symm
  refine Subtype.ext ?_
  have h1 : (((Pm (Q := Q) c.1).shift (-(dgr c + 1))).differential x : PU (Q := Q) c.1).1 = -((dgr c).negOnePow • dG Q x.1) := by
    refine (congrArg (Subtype.val (p := (· ∈ PU (Q := Q) c.1))) (shift_differential_apply (Pm (Q := Q) c.1) (-(dgr c + 1)) x)).trans ?_
    rw [Int.negOnePow_neg, Int.negOnePow_succ, Units.neg_smul]; rfl
  have h2 : dG Q (ar c * x.1 + y.1) = ar c * (-(-((dgr c).negOnePow • dG Q x.1))) + (dG Q (ar c) * x.1 + dG Q y.1) := by
    rw [map_add, dG_mul (ar_mem c), neg_neg, mul_smul_comm]; abel
  refine h2.trans ?_
  rw [← h1, ← cφ_apply hF c hd x]; rfl

/-- **(CELL)** the cone of `P_s[-|c|-1] → V` is `V + c Γ` -/
noncomputable def cIso {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (hc : c ∉ F) (hF' : ∀ c' ∈ insert c F, dG Q (ar c') ∈ VF (insert c F)) :
    ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) (cone (cφ hF c hd)) ≅ ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) (Vm (insert c F) hF') :=
  closedIsoOf (M := cone (cφ hF c hd)) (N := Vm (insert c F) hF') (cE hF c hd hc hF') (gr_iff (cE hF c hd hc hF') (cE_gr hF c hd hc hF')) (cE_d hF c hd hc hF')

theorem cell_step {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F) (c : Arr Q) (hd : dG Q (ar c) ∈ VF F) (hc : c ∉ F) (hF' : ∀ c' ∈ insert c F, dG Q (ar c') ∈ VF (insert c F))
    {C : ObjectProperty (Ho (gam Q))} [C.IsTriangulated] [C.IsClosedUnderIsomorphisms] (hP : ∀ k, C (Hof (Pm (Q := Q) k))) (hC : C (Hof (Vm F hF))) : C (Hof (Vm (insert c F) hF')) := by
  have h1 : C (Hof ((Pm (Q := Q) c.1).shift (-(dgr c + 1)))) := C.le_shift (-(dgr c + 1)) _ (hP c.1)
  have h2 : C (Hof (cone (cφ hF c hd))) := cl_cone (cφ hF c hd) h1 hC
  exact C.prop_of_iso ((dgClosedToHomotopy ℂ).mapIso (cIso hF c hd hc hF')) h2

end Cell

/-- adding a finite set of arrows whose differentials are in `V` -/
theorem cell_add {C : ObjectProperty (Ho (gam Q))} [C.IsTriangulated] [C.IsClosedUnderIsomorphisms] (hP : ∀ k, C (Hof (Pm (Q := Q) k))) {F : Set (Arr Q)} (hF : ∀ c ∈ F, dG Q (ar c) ∈ VF F)
    (hC : C (Hof (Vm F hF))) {G : Set (Arr Q)} (hG : G.Finite) (hd : ∀ c ∈ G, dG Q (ar c) ∈ VF F) : ∀ hF', C (Hof (Vm (F ∪ G) hF')) := by
  induction G, hG using Set.Finite.induction_on with
  | empty => intro hF'; rwa [Vm_congr (Set.union_empty F) hF' hF]
  | @insert c G _ _ ih =>
    intro hF'
    have hF1 : ∀ c' ∈ F ∪ G, dG Q (ar c') ∈ VF (F ∪ G) := fun c' hc' => VF_mono Set.subset_union_left (hc'.elim (hF c') fun h => hd c' (Set.mem_insert_of_mem _ h))
    have h1 := ih (fun c' hc' => hd c' (Set.mem_insert_of_mem _ hc')) hF1
    by_cases hc : c ∈ F ∪ G
    · have e : F ∪ insert c G = F ∪ G := by rw [Set.union_insert, Set.insert_eq_of_mem hc]
      rwa [Vm_congr e hF' hF1]
    · have e : F ∪ insert c G = insert c (F ∪ G) := Set.union_insert
      have hF2 : ∀ c' ∈ insert c (F ∪ G), dG Q (ar c') ∈ VF (insert c (F ∪ G)) := e ▸ hF'
      rw [Vm_congr e hF' hF2]
      exact cell_step hF1 c (VF_mono Set.subset_union_left (hd c (Set.mem_insert _ _))) hc hF2 hP h1

/-- the arrows into `j` -/
def Into (j : Q) : Set (Arr Q) := {c | c.2.1 = j}

/-- the arrows into `j` with differential 0 -/
def Into0 (j : Q) : Set (Arr Q) := {c | c.2.1 = j ∧ dG Q (ar c) = 0}

theorem Into0_d (j : Q) : ∀ c ∈ Into0 j, dG Q (ar c) ∈ VF (Into0 j) := fun c hc => by rw [hc.2]; exact Submodule.zero_mem _

theorem Into_d0 (j : Q) (c : Arr Q) (hc : c ∈ Into j) : dG Q (ar c) ∈ VF (Into0 j) := by
  have key : ∀ x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)), ei j * x ∈ VF (Into0 j) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, e, rfl, he⟩ := hx
      by_cases hb : b = j
      · rw [arrow_l j e hb]; exact Submodule.subset_span ⟨⟨a, b, e⟩, ⟨hb, he⟩, rfl⟩
      · rw [arrow_l0 j e hb]; exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => show ei j * (x * c.unop) ∈ _; rw [← mul_assoc]; exact VF_mul' hx _
  have h1 : ei j * ar c = ar c := arrow_l j c.2.2 hc
  rw [← h1, d_ei_mul]
  exact key _ (d_arrow_mem c.2.2)

theorem Into_d (j : Q) : ∀ c ∈ Into j, dG Q (ar c) ∈ VF (Into j) := fun c hc => VF_mono (show Into0 j ⊆ Into j from fun _ h => h.1) (Into_d0 j c hc)

/-- `I_j` is the right ideal of the arrows into `j` -/
theorem VF_Into (j : Q) : VF (Into j) = IU j := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨arrow_l j c.2.2 hc, eps_arrow j c.2.2⟩
  · have key : ∀ x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q), ei j * x ∈ VF (Into j) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, b, e, rfl⟩ := hx
        by_cases hb : b = j
        · rw [arrow_l j e hb]; exact Submodule.subset_span ⟨⟨a, b, e⟩, hb, rfl⟩
        · rw [arrow_l0 j e hb]; exact Submodule.zero_mem _
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => show ei j * (x * c.unop) ∈ _; rw [← mul_assoc]; exact VF_mul' hx _
    rw [← hx.1]; exact key x (IU_le j hx)

/-- **(CELL)** a triangulated class of the homotopy category with all `P_k` has all `I_j` -/
theorem cellI (C : ObjectProperty (Ho (gam Q))) [C.IsTriangulated] [C.IsClosedUnderIsomorphisms] (hP : ∀ k, C (Hof (Pm (Q := Q) k))) (j : Q) : C (Hof (Im j)) := by
  have h0 : ∀ c ∈ (∅ : Set (Arr Q)), dG Q (ar c) ∈ VF ∅ := fun c hc => hc.elim
  have hz : C (Hof (Vm ∅ h0)) := by
    refine C.prop_of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← Hm_id, hm_zero_iff]
    refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Subtype.ext (by
      have h3 : VF (Q := Q) ∅ = ⊥ := by unfold VF; rw [Set.image_empty, Submodule.span_empty]
      exact (Submodule.mem_bot _).1 (h3.le x.2))
    rw [hx, map_zero, map_zero, map_zero]
    show (0 : Vm ∅ h0) = (Vm ∅ h0).differential 0 + 0
    rw [map_zero, add_zero]
  have e1 : ∅ ∪ Into0 j = Into0 j := Set.empty_union _
  have h1 : C (Hof (Vm (Into0 j) (Into0_d j))) := by
    rw [← Vm_congr e1 (e1.symm ▸ Into0_d j) (Into0_d j)]
    exact cell_add hP h0 hz (Set.toFinite (Into0 j)) (fun c hc => by rw [hc.2]; exact Submodule.zero_mem _) _
  have e2 : Into0 j ∪ Into j = Into j := Set.union_eq_right.2 (show Into0 j ⊆ Into j from fun _ h => h.1)
  have h2 : C (Hof (Vm (Into j) (Into_d j))) := by
    rw [← Vm_congr e2 (e2.symm ▸ Into_d j) (Into_d j)]
    exact cell_add hP (Into0_d j) h1 (Set.toFinite (Into j)) (Into_d0 j) _
  have e3 : Vm (Into j) (Into_d j) = Im j := sub_congr (VF_Into j) _ _ _ _
  rwa [e3] at h2

/-- **(CELL)** a triangulated class of the homotopy category with all `P_k` has all `S_k` -/
theorem cells : CELLS Q := by
  intro C hC1 hC2 hP k
  exact cl_cone (incl k) (cellI C hP k) (hP k)

end SIMPLESN.TW.TG

end

section

namespace SIMPLESN.TW.TG

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES TWIST DN TWGEN

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- `S_i` is in the image of `D` under `G` -/
def SIM (i : Q) : Prop := ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ (So Q i).obj)

/-- step 6 at the node `i` as a named hypothesis: `G` maps `D` to `D` -/
def STAi (i : Q) : Prop := ∀ E : DQ Q, (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj E.obj)

/-- the restriction of `G` to `D` -/
noncomputable abbrev GDf {i : Q} (hG : STAi i) : DQ Q ⥤ DQ Q := (FinCoh (gam Q) ⊓ KProj (gam Q)).lift ((FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) hG

theorem GDf_full {i : Q} (hG : STAi i) (h7 : FFD i) : (GDf hG).Full where
  map_surjective {E F} f := by
    obtain ⟨g, hg⟩ := (h7 E F).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

/-- the cone `C` of `M J → M` has the property that `z e_j` is a boundary for each cocycle `z` and each `j ≠ i` -/
theorem Bd_Gi (i : Q) (M : Mdl (gam Q)) : Bd {i} (cone (Gi (JI i) M)) := by
  rintro j hj ⟨x, y⟩ hxy
  have h0 := (cone_differential_apply (Gi (JI i) M) (x, y)).symm.trans hxy
  have h1 : closedHom (Gi (JI i) M) x + M.differential y = 0 := congrArg Prod.snd h0
  rw [Gi_apply] at h1
  have hJ : ei j ∈ (JI i).J := (mem_JI i _).2 (eps_ne fun h => hj h.symm)
  refine ⟨((⟨op (ei j) • y, UJ_mk (JI i) M hJ y⟩, 0) : GM (JI i) M × M), (cone_differential_apply (Gi (JI i) M) (⟨op (ei j) • y, UJ_mk (JI i) M hJ y⟩, 0)).trans (Prod.ext ?_ ?_)⟩
  · refine Subtype.ext ?_
    show -M.differential (op (ei j) • y) = op (ei j) • x.1
    rw [d_op, eq_neg_of_add_eq_zero_left h1, smul_neg]
  · show closedHom (Gi (JI i) M) _ + M.differential 0 = op (ei j) • y
    rw [Gi_apply, map_zero, add_zero]

/-- **Step 8.** `G` is essentially surjective on `D` -/
theorem ess_i (hQ : NOC Q) {i : Q} (h1 : TRI i) (hG : STAi i) (h8 : SIM i) (h7 : FFD i) : (GDf hG).EssSurj := by
  obtain ⟨_, _⟩ := h1
  have := GDf_full hG h7
  let _ : (GDf hG).CommShift ℤ := ObjectProperty.commShiftLift (FinCoh (gam Q) ⊓ KProj (gam Q)) ((FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) hG
  have : (GDf hG).IsTriangulated := ObjectProperty.isTriangulated_lift (FinCoh (gam Q) ⊓ KProj (gam Q)) ((FinCoh (gam Q) ⊓ KProj (gam Q)).ι ⋙ GI i) hG
  have hS : (GDf hG).essImage (So Q i) := by
    obtain ⟨E', ⟨e⟩⟩ := h8
    exact ⟨E', ⟨ObjectProperty.isoMk _ e⟩⟩
  refine ⟨fun E => ?_⟩
  have g1 := (hG E).1
  have g2 := (hG E).2
  have hc : (GDf hG).essImage (ofM (cone (Gi (JI i) E.obj.obj)) (cone_fin (Gi (JI i) E.obj.obj) g1 E.property.1) (kproj_cone (Gi (JI i) E.obj.obj) g2 E.property.2)) :=
    gent hQ {i} (GDf hG).essImage inferInstance inferInstance (fun j hj => by rw [Set.mem_singleton_iff.1 hj]; exact hS) _ (Bd_Gi i E.obj.obj)
  exact cl_cone2 (C := (GDf hG).essImage) (Gi (JI i) E.obj.obj) g1 g2 E.property.1 E.property.2 ((GDf hG).obj_mem_essImage E) hc

/-- **Step 8** in the form of the interface -/
theorem ess (hQ : NOC Q) (h1 : ∀ i : Q, TRI i) (h6 : STAB Q) (h8 : ∀ i : Q, IsEmpty (i ⟶ i) → SIM i) : ESS Q := fun i hi h7 E => by
  obtain ⟨E', ⟨e⟩⟩ := (ess_i hQ (h1 i) (h6 i hi) (h8 i hi) h7).mem_essImage E
  exact ⟨E', ⟨(FinCoh (gam Q) ⊓ KProj (gam Q)).ι.mapIso e⟩⟩

end SIMPLESN.TW.TG

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

variable (Q) in
/-- the inclusion of `D` into the homotopy category -/
noncomputable abbrev inD : DQ Q ⥤ Ho (gam Q) := (FinCoh (gam Q) ⊓ KProj (gam Q)).ι

/-- step 1: `G` commutes with the shifts and is triangulated -/
def TRI (i : Q) : Prop := ∃ _ : (GI i).CommShift ℤ, (GI i).IsTriangulated

/-- step 7 for `P_i`: `G` is bijective on the maps `P_i → F[n]`, for each `F` in `D` -/
def FFPD (i : Q) : Prop := ∀ F : DQ Q, FFP i i F.obj

/-- `Φ` is a triangulated and linear quasi-inverse of `G` on `D` -/
def IsQInv (i : Q) (Φ : DQ Q ⥤ DQ Q) : Prop :=
  Φ.IsEquivalence ∧ (∃ _ : Φ.Additive, Φ.Linear ℂ) ∧ (∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated) ∧ Nonempty (Φ ⋙ inD Q ⋙ GI i ≅ inD Q)

variable (Q) in
/-- what the other parts give for a quiver without oriented circle -/
def INPUT : Prop := (∀ i : Q, IsEmpty (i ⟶ i) → TRI i) ∧ BASIS Q ∧ KEYS Q ∧ GENS Q ∧ STAB Q ∧ ESS Q ∧ ∀ i : Q, IsEmpty (i ⟶ i) → FFD i

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the elements `x` of degree `-1 - n` with `x e_i = x` and `dx ∈ M J` -/
def BXn (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) : Prop := x ∈ M.grading (-1 - n) ∧ op (ei i) • x = x ∧ M.differential x ∈ UJ (JI i) M

/-- the map `β_n(x) : S_i[n] → M J`, `(w, u) ↦ x w + (-1)^n dx u`, as a statement on the values -/
def IsBn (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) (g : Cl ((Sm i).shift n) (GM (JI i) M)) : Prop :=
  ∀ (w : Im i) (u : Pm i), (closedHom g ((w, u) : Im i × Pm i)).1 = op w.1 • x + n.negOnePow • op u.1 • M.differential x

/-- `m ∈ M J + dM` -/
def InB (i : Q) (M : Mdl (gam Q)) (m : M) : Prop := ∃ a ∈ UJ (JI i) M, ∃ y, m = a + M.differential y

/-- step 9 (a) for all shifts: `β_n` is onto up to homotopy, and `β_n(x)` is homotopic to 0 if and only if `x ∈ M J + dM` -/
def BetN (i : Q) (M : Mdl (gam Q)) : Prop := ∀ n : ℤ,
  (∀ g : Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M), ∃ (x : M) (b : Cl ((Sm i).shift n) (GM (JI i) M)), BXn i M n x ∧ IsBn i M n x b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = g) ∧
  ∀ x : M, BXn i M n x → ∃ b : Cl ((Sm i).shift n) (GM (JI i) M), IsBn i M n x b ∧ (Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = 0 ↔ InB i M x)

/-- the finite homogeneous basis for all shifts: a basis `β_n(x n k)` of each `Hom(S_i[n], M J)`, finitely many vectors in all, such that the `x n k` are a basis of `{m : dm ∈ M J} / (M J + dM)` -/
def FamAt (i : Q) (M : Mdl (gam Q)) : Prop :=
  ∃ (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M))) (x : ∀ n : ℤ, Fin (d n) → M),
    {n | d n ≠ 0}.Finite ∧ (∀ n k, BXn i M n (x n k) ∧ ∃ b, IsBn i M n (x n k) b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = B n k) ∧
    ∀ [Fintype (Σ n : ℤ, Fin (d n))],
      (∀ m : M, M.differential m ∈ UJ (JI i) M → ∃ c : (Σ n : ℤ, Fin (d n)) → ℂ, InB i M (m - ∑ p, c p • x p.1 p.2)) ∧
      ∀ c : (Σ n : ℤ, Fin (d n)) → ℂ, InB i M (∑ p, c p • x p.1 p.2) → ∀ p, c p = 0

variable (Q) in
/-- FAM: `FamAt` holds if the cone of `M J → M` has finite-dimensional cohomology -/
def FAM : Prop := ∀ (i : Q) (M : Mdl (gam Q)), BetN i M → FinCoh (gam Q) (Hof (cone (Gi (JI i) M))) → FamAt i M

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Key

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the cone of the inclusion `M J → M`; it has the cohomology of `M / M J` -/
noncomputable abbrev CJ (i : Q) (M : Mdl (gam Q)) : Mdl (gam Q) := cone (Gi (JI i) M)

section Basis

variable (i : Q) (M : Mdl (gam Q))

/-- `V = {y : dy ∈ M J}` -/
noncomputable def VV : Submodule ℂ M := ((UJ (JI i) M).restrictScalars ℂ).comap M.differential

/-- `N = M J + dM` -/
noncomputable def NJ : Submodule ℂ M := (UJ (JI i) M).restrictScalars ℂ ⊔ LinearMap.range M.differential

theorem mem_VV {y : M} : y ∈ VV i M ↔ M.differential y ∈ UJ (JI i) M := Iff.rfl

theorem mem_NN {y : M} : y ∈ NJ i M ↔ ∃ a ∈ UJ (JI i) M, ∃ z : M, y = a + M.differential z := by
  unfold NJ
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, _, ⟨z, rfl⟩, h⟩; exact ⟨a, ha, z, h.symm⟩
  · rintro ⟨a, ha, z, h⟩; exact ⟨a, ha, _, ⟨z, rfl⟩, h.symm⟩

theorem dec_smulC (q : ℤ) (c : ℂ) (y : M) : dec M q (c • y) = c • dec M q y := by
  unfold dec; rw [DirectSum.decompose_smul]; rfl

/-- the projector `y ↦ y_q e_i` -/
noncomputable def PP (q : ℤ) : M →ₗ[ℂ] M where
  toFun y := op (ei i) • dec M q y
  map_add' x y := by rw [dec_add, smul_add]
  map_smul' c y := by rw [dec_smulC, RingHom.id_apply, smul_comm]

theorem PP_apply (q : ℤ) (y : M) : PP i M q y = op (ei i) • dec M q y := rfl

theorem PP_UJ (q : ℤ) {y : M} (hy : y ∈ UJ (JI i) M) : PP i M q y ∈ UJ (JI i) M := Submodule.smul_mem _ _ (UJ_dec _ M _ hy)

theorem PP_d (q : ℤ) (y : M) : M.differential (PP i M q y) = PP i M (q + 1) (M.differential y) := by
  rw [PP_apply, PP_apply, M.isCurvedDGRightModule.leibniz_of_map_eq_zero _ (d_ei i), dec_d]

theorem PP_VV (q : ℤ) : ∀ y ∈ VV i M, PP i M q y ∈ VV i M := fun y hy => by
  rw [mem_VV, PP_d]; exact PP_UJ i M _ hy

theorem PP_NN (q : ℤ) : ∀ y ∈ NJ i M, PP i M q y ∈ NJ i M := fun y hy => by
  obtain ⟨a, ha, z, rfl⟩ := (mem_NN i M).1 hy
  refine (mem_NN i M).2 ⟨PP i M q a, PP_UJ i M q ha, PP i M (q - 1) z, ?_⟩
  rw [PP_d, sub_add_cancel, map_add]

theorem sub_ei_mem (y : M) : y - op (ei i) • y ∈ UJ (JI i) M := by
  have h1 : y - op (ei i) • y = op (1 - ei i) • y := by rw [MulOpposite.op_sub, sub_smul, op_one, one_smul]
  rw [h1]; exact UJ_mk _ M (show eps i (1 - ei i) = 0 by rw [map_sub, map_one, eps_self, sub_self]) y

/-- the `y` with BX for `M[-n]`: degree `-1 - n`, `y e_i = y`, `dy ∈ M J` -/
noncomputable def Vn (n : ℤ) : Submodule ℂ M where
  carrier := {y | y ∈ M.grading (-1 - n) ∧ op (ei i) • y = y ∧ M.differential y ∈ UJ (JI i) M}
  add_mem' {x y} hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by rw [smul_add, hx.2.1, hy.2.1], by rw [map_add]; exact Submodule.add_mem _ hx.2.2 hy.2.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, smul_zero _, by rw [map_zero]; exact Submodule.zero_mem _⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, by rw [smul_comm, hx.2.1], by rw [map_smul]; exact ((UJ (JI i) M).restrictScalars ℂ).smul_mem c hx.2.2⟩

theorem Vn_le (n : ℤ) : Vn i M n ≤ VV i M := fun _ h => h.2.2

theorem PP_mem {q n : ℤ} (hq : q = -1 - n) {y : M} (hy : y ∈ VV i M) : PP i M q y ∈ Vn i M n :=
  ⟨hq ▸ act_mem M (zero_add q) (ei_mem i) (SetLike.coe_mem _), by rw [PP_apply, ← act_mul, ei_mul], PP_VV i M q y hy⟩

theorem PP_self {n : ℤ} {y : M} (hy : y ∈ Vn i M n) : PP i M (-1 - n) y = y := by
  rw [PP_apply, show dec M (-1 - n) y = y from DirectSum.decompose_of_mem_same _ hy.1]; exact hy.2.1

theorem PP_ne {m q : ℤ} (hq : -1 - m ≠ q) {y : M} (hy : y ∈ Vn i M m) : PP i M q y = 0 := by
  rw [PP_apply, show dec M q y = 0 from DirectSum.decompose_of_mem_ne _ hy.1 hq, smul_zero]

/-- `y` is the sum of its parts `y_q e_i` modulo `M J` -/
theorem sum_PP (y : M) : ∃ s : Finset ℤ, y - ∑ q ∈ s, PP i M q y ∈ NJ i M := by
  classical
  refine ⟨(DirectSum.decompose M.grading y).support, (mem_NN i M).2 ⟨_, sub_ei_mem i M y, 0, ?_⟩⟩
  rw [map_zero, add_zero]
  refine congrArg (y - ·) ?_
  conv_rhs => rw [← DirectSum.sum_support_decompose M.grading y, Finset.smul_sum]
  rfl

/-- `W = V / N`, the cohomology of `M / M J` -/
abbrev WW : Type := VV i M ⧸ (NJ i M).comap (VV i M).subtype

/-- the class of an element of `V` -/
noncomputable abbrev cW : VV i M →ₗ[ℂ] WW i M := ((NJ i M).comap (VV i M).subtype).mkQ

theorem cW_eq {J : Type} [Fintype J] (c : J → ℂ) (x : J → VV i M) (y : VV i M) : cW i M y = ∑ j, c j • cW i M (x j) ↔ y.1 - ∑ j, c j • (x j).1 ∈ NJ i M := by
  have h1 : ∑ j, c j • cW i M (x j) = cW i M (∑ j, c j • x j) := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  rw [h1, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sub, map_sum]
  rfl

theorem cW_zero {J : Type} [Fintype J] (c : J → ℂ) (x : J → VV i M) : ∑ j, c j • cW i M (x j) = 0 ↔ ∑ j, c j • (x j).1 ∈ NJ i M := by
  have h1 : ∑ j, c j • cW i M (x j) = cW i M (∑ j, c j • x j) := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sum]
  rfl

/-- the projector on the classes -/
noncomputable def PW (q : ℤ) : WW i M →ₗ[ℂ] WW i M :=
  Submodule.mapQ _ _ ((PP i M q).restrict (PP_VV i M q)) fun y hy => PP_NN i M q y.1 hy

theorem PW_apply (q : ℤ) (y : VV i M) : PW i M q (cW i M y) = cW i M ⟨PP i M q y.1, PP_VV i M q y.1 y.2⟩ := rfl

/-- the part of the degree `-1 - n` of `W` -/
noncomputable def Un (n : ℤ) : Submodule ℂ (WW i M) := ((Vn i M n).comap (VV i M).subtype).map (cW i M)

theorem mem_Un {n : ℤ} {w : WW i M} : w ∈ Un i M n ↔ ∃ y : VV i M, y.1 ∈ Vn i M n ∧ cW i M y = w := Iff.rfl

theorem Un_indep : iSupIndep (Un i M) := by
  refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun u hu hu' => ?_
  have h1 : ⨆ j, ⨆ (_ : j ≠ n), Un i M j ≤ LinearMap.ker (PW i M (-1 - n)) := iSup₂_le fun m hm w hw => by
    obtain ⟨y, hy, rfl⟩ := (mem_Un i M).1 hw
    rw [LinearMap.mem_ker, PW_apply]
    have : (⟨PP i M (-1 - n) y.1, PP_VV i M _ y.1 y.2⟩ : VV i M) = 0 := Subtype.ext (PP_ne i M (by omega) hy)
    rw [this, map_zero]
  have h2 := LinearMap.mem_ker.1 (h1 hu')
  obtain ⟨y, hy, rfl⟩ := (mem_Un i M).1 hu
  rw [PW_apply] at h2
  have : (⟨PP i M (-1 - n) y.1, PP_VV i M _ y.1 y.2⟩ : VV i M) = y := Subtype.ext (PP_self i M hy)
  rwa [this] at h2

theorem Un_top : ⨆ n, Un i M n = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨y, rfl⟩ := ((NJ i M).comap (VV i M).subtype).mkQ_surjective w
  obtain ⟨s, hs⟩ := sum_PP i M y.1
  have h1 : cW i M y = ∑ q ∈ s, cW i M ⟨PP i M q y.1, PP_VV i M q y.1 y.2⟩ := by
    rw [← map_sum, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sub, map_sum]
    exact hs
  show cW i M y ∈ _
  rw [h1]
  refine Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem (-1 - q) ?_
  exact (mem_Un i M).2 ⟨_, PP_mem i M (by ring) y.2, rfl⟩

theorem Un_int : DirectSum.IsInternal (Un i M) := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨Un_indep i M, Un_top i M⟩

theorem CJ_d (a : UJ (JI i) M) (y : M) : (CJ i M).differential ((a, y) : UJ (JI i) M × M) = ((-(GM (JI i) M).differential a, a.1 + M.differential y) : UJ (JI i) M × M) :=
  (cone_differential_apply (Gi (JI i) M) (a, y)).trans (Prod.ext rfl (congrArg (· + M.differential y) (Gi_apply (JI i) M a)))

/-- the second component of a cocycle of the cone lies in `V` -/
theorem CJ_cyc {z : CJ i M} (hz : (CJ i M).differential z = 0) : (z : UJ (JI i) M × M).1.1 = -M.differential (z : UJ (JI i) M × M).2 := by
  have h1 : (z : UJ (JI i) M × M).1.1 + M.differential (z : UJ (JI i) M × M).2 = 0 := congrArg (fun t : UJ (JI i) M × M => t.2) ((CJ_d i M _ _).symm.trans hz)
  exact eq_neg_of_add_eq_zero_left h1

theorem CJ_VV {z : CJ i M} (hz : (CJ i M).differential z = 0) : (z : UJ (JI i) M × M).2 ∈ VV i M := by
  have h1 := (UJ (JI i) M).neg_mem (z : UJ (JI i) M × M).1.2
  rw [CJ_cyc i M hz, neg_neg] at h1
  exact h1

/-- the cocycle `(-dy, y)` for `y ∈ V` -/
noncomputable def vC (y : VV i M) : CJ i M := ((⟨-M.differential y.1, (UJ (JI i) M).neg_mem y.2⟩, y.1) : UJ (JI i) M × M)

theorem vC_d (y : VV i M) : (CJ i M).differential (vC i M y) = 0 := by
  refine (CJ_d i M _ _).trans (Prod.ext (Subtype.ext ?_) ?_)
  · show -M.differential (-M.differential y.1) = 0
    rw [map_neg, sq0, neg_zero, neg_zero]
  · show -M.differential y.1 + M.differential y.1 = 0
    exact neg_add_cancel _

/-- `W` is finite-dimensional if the cohomology of the cone is -/
theorem WW_fin (h : FinCoh (gam Q) (Hof (CJ i M))) : Module.Finite ℂ (WW i M) := by
  obtain ⟨V0, hV0, hz⟩ := (fin_iff (CJ i M)).1 h
  have : Module.Finite ℂ V0 := Module.Finite.iff_fg.2 hV0
  let K := LinearMap.ker (CJ i M).differential
  have h1 : Module.Finite ℂ (V0.comap K.subtype) := Module.Finite.of_injective (K.subtype.restrict (p := V0.comap K.subtype) (q := V0) fun x hx => hx) (fun a b hab => by
    apply Subtype.ext; apply Subtype.ext; exact congrArg (fun t : V0 => (t : CJ i M)) hab)
  let φ : K →ₗ[ℂ] VV i M :=
    { toFun := fun z => ⟨(z.1 : UJ (JI i) M × M).2, CJ_VV i M z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_surjective (((cW i M).comp φ).comp (V0.comap K.subtype).subtype) fun w => ?_
  obtain ⟨y, rfl⟩ := ((NJ i M).comap (VV i M).subtype).mkQ_surjective w
  obtain ⟨u, hu, ⟨a, z⟩, hy⟩ := hz (vC i M y) (vC_d i M y)
  have huk : (CJ i M).differential u = 0 := by
    have h2 := vC_d i M y
    rw [hy, map_add, sq0, add_zero] at h2; exact h2
  refine ⟨⟨⟨u, huk⟩, hu⟩, ?_⟩
  show cW i M (φ ⟨u, huk⟩) = cW i M y
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine (mem_NN i M).2 ⟨-a.1, (UJ (JI i) M).neg_mem a.2, -z, ?_⟩
  have h3 : y.1 = (u : UJ (JI i) M × M).2 + (a.1 + M.differential z) := congrArg (fun t : UJ (JI i) M × M => t.2) (hy.trans (congrArg (u + ·) (CJ_d i M a z)))
  show (u : UJ (JI i) M × M).2 - y.1 = _
  rw [h3, map_neg]; abel

end Basis

section Theta

variable {i : Q} {M : Mdl (gam Q)}

/-- the values fix the closed map -/
theorem isBn_uniq {n : ℤ} {x : M} {b b' : Cl ((Sm i).shift n) (GM (JI i) M)} (h : IsBn i M n x b) (h' : IsBn i M n x b') : b = b' :=
  closedHom_ext fun ⟨w, u⟩ => Subtype.ext ((h w u).trans (h' w u).symm)

theorem isBn_add {n : ℤ} {x x' : M} {b b' : Cl ((Sm i).shift n) (GM (JI i) M)} (h : IsBn i M n x b) (h' : IsBn i M n x' b') : IsBn i M n (x + x') (b + b') := fun w u => by
  rw [closedHom_add, LinearMap.add_apply]
  refine (congrArg₂ (· + ·) (h w u) (h' w u)).trans ?_
  rw [map_add, smul_add, smul_add, smul_add]; abel

theorem isBn_smul {n : ℤ} {x : M} {b : Cl ((Sm i).shift n) (GM (JI i) M)} (c : ℂ) (h : IsBn i M n x b) : IsBn i M n (c • x) (c • b) := fun w u => by
  rw [closedHom_smul, LinearMap.smul_apply]
  refine (congrArg (c • ·) (h w u)).trans ?_
  rw [map_smul, smul_add, smul_comm c (op w.1), Units.smul_def, Units.smul_def, smul_comm c (((n.negOnePow : ℤˣ) : ℤ)), smul_comm c (op u.1)]

/-- `x ↦ [β_n(x)]` is a linear map onto `Hom(S_i[n], M J)` with the kernel `M J + dM` -/
theorem theta_ex (hB : BetN i M) (n : ℤ) : ∃ θ : Vn i M n →ₗ[ℂ] (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M)),
    (∀ x, ∃ b, IsBn i M n x.1 b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = θ x) ∧ Function.Surjective θ ∧ ∀ x, θ x = 0 ↔ x.1 ∈ NJ i M := by
  choose b hb hb0 using fun x : Vn i M n => (hB n).2 x.1 x.2
  refine ⟨{ toFun := fun x => Hm (M := (Sm i).shift n) (N := GM (JI i) M) (b x)
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_ }, fun x => ⟨b x, hb x, rfl⟩, fun g => ?_, fun x => (hb0 x).trans (mem_NN i M).symm⟩
  · rw [isBn_uniq (hb (x + y)) (isBn_add (hb x) (hb y))]; exact Hm_add _ _
  · rw [isBn_uniq (hb (c • x)) (isBn_smul c (hb x))]; exact Hm_smul _ _
  · obtain ⟨x, b', hx, hb', rfl⟩ := (hB n).1 g
    exact ⟨⟨x, hx⟩, congrArg (fun t => Hm (M := (Sm i).shift n) (N := GM (JI i) M) t) (isBn_uniq (hb ⟨x, hx⟩) hb')⟩

/-- the degree part `U_n` of `W` is `Hom(S_i[n], M J)` -/
theorem theta_equiv (hB : BetN i M) (n : ℤ) : ∃ e : Un i M n ≃ₗ[ℂ] (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M)),
    ∀ (x : VV i M) (hx : x.1 ∈ Vn i M n), ∃ b, IsBn i M n x.1 b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = e ⟨cW i M x, (mem_Un i M).2 ⟨x, hx, rfl⟩⟩ := by
  obtain ⟨θ, h1, h2, h3⟩ := theta_ex hB n
  let ρ : Vn i M n →ₗ[ℂ] Un i M n := ((cW i M).comp (Submodule.inclusion (Vn_le i M n))).codRestrict (Un i M n) fun y => (mem_Un i M).2 ⟨⟨y.1, Vn_le i M n y.2⟩, y.2, rfl⟩
  have hρ : Function.Surjective ρ := fun ⟨w, hw⟩ => by
    obtain ⟨y, hy, rfl⟩ := (mem_Un i M).1 hw
    exact ⟨⟨y.1, hy⟩, rfl⟩
  have hk : LinearMap.ker ρ = LinearMap.ker θ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h3]
    constructor
    · intro h
      have h4 : cW i M ⟨y.1, Vn_le i M n y.2⟩ = 0 := congrArg Subtype.val h
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h4
    · intro h
      refine Subtype.ext ?_
      show cW i M ⟨y.1, Vn_le i M n y.2⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact h
  let e := (ρ.quotKerEquivOfSurjective hρ).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans (θ.quotKerEquivOfSurjective h2))
  refine ⟨e, fun x hx => ?_⟩
  obtain ⟨b, hb, hb'⟩ := h1 ⟨x.1, hx⟩
  refine ⟨b, hb, hb'.trans ?_⟩
  have h4 : (ρ.quotKerEquivOfSurjective hρ).symm (ρ ⟨x.1, hx⟩) = (LinearMap.ker ρ).mkQ ⟨x.1, hx⟩ := (LinearEquiv.symm_apply_eq _).2 rfl
  show _ = (θ.quotKerEquivOfSurjective h2) ((Submodule.quotEquivOfEq _ _ hk) ((ρ.quotKerEquivOfSurjective hρ).symm (ρ ⟨x.1, hx⟩)))
  rw [h4]; rfl

end Theta

/-- **STEP 9 (b), the finite homogeneous basis**, the text of ob-lean-twtri -/
theorem fam_of : FAM Q := fun i M hN hM => by
  classical
  have := WW_fin i M hM
  let b (n : ℤ) := Module.finBasis ℂ (Un i M n)
  let B := (Un_int i M).collectedBasis b
  have hB (p) : B p = (b p.1 p.2 : WW i M) := congrFun ((Un_int i M).collectedBasis_coe b) p
  have hfin : Finite (Σ n : ℤ, Fin (Module.finrank ℂ (Un i M n))) := Module.Finite.finite_basis B
  have hx (n : ℤ) (p : Fin (Module.finrank ℂ (Un i M n))) : ∃ y : VV i M, y.1 ∈ Vn i M n ∧ cW i M y = (b n p : WW i M) := (mem_Un i M).1 (b n p).2
  choose x hx1 hx2 using hx
  choose e he using fun n => theta_equiv hN n
  refine ⟨fun n => Module.finrank ℂ (Un i M n), fun n => (b n).map (e n), fun n p => (x n p).1, ?_, fun n k => ⟨hx1 n k, ?_⟩, ?_⟩
  · refine (Set.finite_range fun p : (Σ n : ℤ, Fin (Module.finrank ℂ (Un i M n))) => p.1).subset fun n hn => ?_
    exact ⟨⟨n, ⟨0, Nat.pos_of_ne_zero hn⟩⟩, rfl⟩
  · obtain ⟨g, hg, hg'⟩ := he n (x n k) (hx1 n k)
    refine ⟨g, hg, hg'.trans ((congrArg (e n) (Subtype.ext (hx2 n k))).trans ((b n).map_apply (e n) k).symm)⟩
  · intro hF
    refine ⟨fun m hm => ?_, fun c hc => ?_⟩
    · have h1 : cW i M ⟨m, hm⟩ = ∑ p, B.repr (cW i M ⟨m, hm⟩) p • cW i M (x p.1 p.2) := by
        refine (B.sum_repr _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
        rw [hB, hx2]
      exact ⟨fun p => B.repr (cW i M ⟨m, hm⟩) p, (mem_NN i M).1 ((cW_eq i M _ _ _).1 h1)⟩
    · have h2 := (cW_zero i M c fun p : (Σ n : ℤ, Fin (Module.finrank ℂ (Un i M n))) => x p.1 p.2).2 ((mem_NN i M).2 hc)
      refine Fintype.linearIndependent_iff.1 B.linearIndependent c (Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2)
      rw [hB, hx2]

end Key

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem sgn_mem (i : Q) (M : Mdl (gam Q)) (n : ℤ) (y : M) : n.negOnePow • y ∈ UJ (JI i) M ↔ y ∈ UJ (JI i) M := by
  rcases Int.units_eq_one_or n.negOnePow with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, Submodule.neg_mem_iff]

theorem bx_iff (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) : BX i (M.shift (-n)) x ↔ BXn i M n x := by
  have h1 : (M.shift (-n)).grading (-1) = M.grading (-1 - n) := (shift_grading M (-n) (-1)).trans (by rw [sub_eq_add_neg])
  have h2 : (M.shift (-n)).differential x = n.negOnePow • M.differential x := (shift_differential_apply M (-n) x).trans (by rw [Int.negOnePow_neg])
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨h1 ▸ a, b, (sgn_mem i M n _).1 ?_⟩
    rw [h2] at c; exact c
  · rintro ⟨a, b, c⟩
    refine ⟨h1.symm ▸ a, b, ?_⟩
    rw [h2]; exact (sgn_mem i M n _).2 c

theorem isBn_of {i : Q} {M : Mdl (gam Q)} {n : ℤ} {x : M} {b' : Cl (Sm i) (GM (h := gam Q) (JI i) (M.shift (-n)))} (hb' : IsBet i (M.shift (-n)) x b') {b : Cl ((Sm i).shift n) (GM (JI i) M)}
    (e : ∀ s : Sm i, (closedHom b s).1 = (closedHom b' s).1) : IsBn i M n x b := fun w u => by
  have h2 : (M.shift (-n)).differential x = n.negOnePow • M.differential x := (shift_differential_apply M (-n) x).trans (by rw [Int.negOnePow_neg])
  have h1 := hb' w u
  rw [h2] at h1
  refine (e _).trans (h1.trans ?_)
  show op w.1 • x + op u.1 • (n.negOnePow • M.differential x) = op w.1 • x + n.negOnePow • op u.1 • M.differential x
  rw [Units.smul_def, Units.smul_def, smul_comm]

theorem sgn_d (i : Q) (M : Mdl (gam Q)) (n : ℤ) (y : M) : n.negOnePow • M.differential (n.negOnePow • y) = M.differential y := by
  rw [Units.smul_def n.negOnePow y, map_zsmul, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]

theorem inB_iff (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) : (∃ a ∈ UJ (h := gam Q) (JI i) (M.shift (-n)), ∃ y : M.shift (-n), x = a + (M.shift (-n)).differential y) ↔ InB i M x := by
  have h2 : ∀ y : M, (M.shift (-n)).differential y = n.negOnePow • M.differential y := fun y => (shift_differential_apply M (-n) y).trans (by rw [Int.negOnePow_neg])
  constructor
  · rintro ⟨a, ha, y, hy⟩
    refine ⟨a, ha, n.negOnePow • (show M from y), hy.trans ?_⟩
    rw [h2, Units.smul_def, Units.smul_def, map_zsmul]
  · rintro ⟨a, ha, y, hy⟩
    refine ⟨a, ha, n.negOnePow • (show M from y), hy.trans ?_⟩
    exact congrArg (fun t : M => a + t) ((h2 _).trans (sgn_d i M n y)).symm

/-- `BetN` for `M`, from `BASIS` for the shifts of `M` -/
theorem betN_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (M : Mdl (gam Q)) (hM : ∀ n : ℤ, FFP i i (Hof (M.shift (-n)))) : BetN i M := fun n => by
  obtain ⟨h1, h2⟩ := hB i hl (M.shift (-n)) (hM n)
  refine ⟨fun g => ?_, fun x hx => ?_⟩
  · obtain ⟨g0, rfl⟩ := rep (M := (Sm i).shift n) (N := GM (JI i) M) g
    obtain ⟨f, hf⟩ := tr2 (JI i) (Sm i) M n g0
    obtain ⟨x, b', hx, hb', e⟩ := h1 (Hm f)
    obtain ⟨b, hb⟩ := tr1 (JI i) (Sm i) M n b'
    exact ⟨x, b, (bx_iff i M n x).1 hx, isBn_of hb' hb, (tr0 (JI i) (Sm i) M n hb hf).1 e⟩
  · obtain ⟨b', hb', e⟩ := h2 x ((bx_iff i M n x).2 hx)
    obtain ⟨b, hb⟩ := tr1 (JI i) (Sm i) M n b'
    refine ⟨b, isBn_of hb' hb, ?_⟩
    have h3 : Hm (0 : Cl (Sm i) (GM (h := gam Q) (JI i) (M.shift (-n)))) = 0 := (dgClosedToHomotopy ℂ).map_zero _ _
    have h4 : Hm (M := (Sm i).shift n) (N := GM (JI i) M) (0 : Cl ((Sm i).shift n) (GM (JI i) M)) = 0 := (dgClosedToHomotopy ℂ).map_zero _ _
    have h5 := tr0 (JI i) (Sm i) M n (f := b') (f' := 0) (g := b) (g' := 0) hb fun x => by rw [closedHom_zero, closedHom_zero]; rfl
    rw [h3, h4] at h5
    exact h5.symm.trans (e.trans (inB_iff i M n x))

/-- the map `(w, u) ↦ x u` -/
noncomputable def Lx (i : Q) (M : Mdl (gam Q)) (x : M) : (Im i × Pm i) →ₗ[(Gm Q)ᵐᵒᵖ] M where
  toFun s := op s.2.1 • x
  map_add' s t := by
    show op (s.2.1 + t.2.1) • x = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' c s := by
    show op (s.2.1 * c.unop) • x = c • op s.2.1 • x
    rw [MulOpposite.op_mul, op_unop, mul_smul]

/-- the cone of the inclusion `M J → M` -/
noncomputable abbrev Cn (i : Q) (M : Mdl (gam Q)) : Mdl (gam Q) := cone (Gi (JI i) M)

/-- the map `κ_n(x) : S_i[n][1] → Cone(M J → M)`, `s = (w, u) ↦ (β_n(x)(s), -(-1)^n x u)` -/
theorem kap (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) (hx : BXn i M n x) (b : Cl ((Sm i).shift n) (GM (JI i) M)) (hb : IsBn i M n x b) :
    ∃ g : Cl (h := gam Q) (((Sm i).shift n).shift 1) (Cn i M), ∀ s : Im i × Pm i, closedHom g s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M) := by
  let F : (Im i × Pm i) →ₗ[(Gm Q)ᵐᵒᵖ] (GM (JI i) M × M) := LinearMap.prod (closedHom b) (-(n.negOnePow • Lx i M x))
  have hF : ∀ s, F s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M) := fun s => rfl
  have hdeg : ∀ p (s : Im i × Pm i), s ∈ (((Sm i).shift n).shift 1).grading p → F s ∈ (Cn i M).grading p := fun p s hs => by
    rw [shift_grading] at hs
    rw [cone_grading]
    refine ⟨closedHom_mem b hs, ?_⟩
    rw [shift_grading, cone_grading] at hs
    have h1 : op s.2.1 • x ∈ M.grading p := act_mem M (p := p + 1 + n) (q := -1 - n) (by ring) (show s.2.1 ∈ Gr Q (p + 1 + n) from hs.2) hx.1
    show -(n.negOnePow • op s.2.1 • x) ∈ M.grading p
    rw [Units.smul_def]; exact Submodule.neg_mem _ (zsmul_mem h1 _)
  have hd : ∀ s : Im i × Pm i, (Cn i M).differential (F s) = F ((((Sm i).shift n).shift 1).differential s) := fun s => by
    have e1 : (((Sm i).shift n).shift 1).differential s = -((Sm i).shift n).differential s := shift_one_differential_apply ((Sm i).shift n) s
    have e2 : ((Sm i).shift n).differential s = n.negOnePow • (Sm i).differential s := shift_differential_apply (Sm i) n s
    have e3 : F ((((Sm i).shift n).shift 1).differential s) = -F (((Sm i).shift n).differential s) := (congrArg F e1).trans (map_neg F _)
    refine (cone_differential_apply (Gi (JI i) M) (F s)).trans (Eq.trans ?_ e3.symm)
    refine Prod.ext ?_ ?_
    · show -(GM (JI i) M).differential (closedHom b s) = -closedHom b (((Sm i).shift n).differential s)
      rw [differential_closedHom]
    · obtain ⟨w, u⟩ := s
      have e4 : F (((Sm i).shift n).differential ((w, u) : Im i × Pm i)) = n.negOnePow • F ((Sm i).differential ((w, u) : Im i × Pm i)) := (congrArg F e2).trans (by rw [Units.smul_def, Units.smul_def]; exact map_zsmul F _ _)
      have e5 : ((Sm i).differential ((w, u) : Im i × Pm i) : Im i × Pm i).2.1 = w.1 + dG Q u.1 := by
        rw [Sm_d]; exact congrArg (· + dG Q u.1) (incl_apply i w)
      have e6 : (F (((Sm i).shift n).differential ((w, u) : Im i × Pm i))).2 = -(op (w.1 + dG Q u.1) • x) := by
        rw [e4]
        show n.negOnePow • -(n.negOnePow • op ((Sm i).differential ((w, u) : Im i × Pm i) : Im i × Pm i).2.1 • x) = _
        rw [e5, smul_neg, smul_smul, Int.units_mul_self, one_smul]
      show closedHom (Gi (JI i) M) (closedHom b ((w, u) : Im i × Pm i)) + M.differential (-(n.negOnePow • op u.1 • x)) = -(F (((Sm i).shift n).differential ((w, u) : Im i × Pm i))).2
      rw [e6, neg_neg, Gi_apply, hb w u, map_neg, Units.smul_def n.negOnePow (op u.1 • x), map_zsmul, M.isCurvedDGRightModule.leibniz hx.1, ← Units.smul_def, smul_add, smul_smul]
      have e7 : n.negOnePow * (-1 - n : ℤ).negOnePow = -1 := by
        rw [Int.negOnePow_sub, ← mul_assoc, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]; rfl
      rw [e7, Units.neg_smul, one_smul, MulOpposite.op_add, add_smul]; abel
  refine ⟨closedHomOf (M := ((Sm i).shift n).shift 1) (N := Cn i M) F hdeg hd, fun s => ?_⟩
  exact LinearMap.congr_fun (closedHom_closedHomOf (M := ((Sm i).shift n).shift 1) (N := Cn i M) F hdeg hd) s

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the sign `(-1)^n` as a complex number -/
def sgT (n : ℤ) : ℂ := ((n.negOnePow : ℤˣ) : ℤ)

theorem sgT_smul {M : Type} [AddCommGroup M] [Module ℂ M] (n : ℤ) (m : M) : n.negOnePow • m = sgT n • m := by
  rw [Units.smul_def, sgT, Int.cast_smul_eq_zsmul]

theorem sgT_sq (n : ℤ) : sgT n * sgT n = 1 := by
  unfold sgT; rw [← Int.cast_mul, sgn_sq, Int.cast_one]

noncomputable abbrev S1 (i : Q) (n : ℤ) : Mdl (gam Q) := ((Sm i).shift n).shift 1

theorem S1_cyc (i : Q) (n : ℤ) : (S1 i n).differential (x0 i) = 0 := by
  have e1 : (S1 i n).differential (x0 i) = -((Sm i).shift n).differential (x0 i) := shift_one_differential_apply ((Sm i).shift n) (x0 i)
  have e2 : ((Sm i).shift n).differential (x0 i) = n.negOnePow • (Sm i).differential (x0 i) := shift_differential_apply (Sm i) n (x0 i)
  rw [e1, e2, x0_cyc, smul_zero]; exact neg_zero

theorem S1_line (i : Q) (n : ℤ) (z : S1 i n) (hz : (S1 i n).differential z = 0) : ∃ (c : ℂ) (y : S1 i n), z = c • (show S1 i n from x0 i) + (S1 i n).differential y := by
  obtain ⟨c, y, hy⟩ := Sm_line i (cyc_shift (h := gam Q) (Sm i) n z (cyc_shift (h := gam Q) ((Sm i).shift n) 1 z hz))
  obtain ⟨y1, h1⟩ := bnd_shift (h := gam Q) (Sm i) n y
  obtain ⟨y2, h2⟩ := bnd_shift (h := gam Q) ((Sm i).shift n) 1 y1
  exact ⟨c, y2, hy.trans (congrArg (fun t : Sm i => c • x0 i + t) (h2.trans h1).symm)⟩

/-- the second projection of the cone -/
def sndC (i : Q) (M : Mdl (gam Q)) : Cn i M →ₗ[ℂ] M where
  toFun z := (show GM (JI i) M × M from z).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sndC_d (i : Q) (M : Mdl (gam Q)) (z : GM (JI i) M × M) : sndC i M ((Cn i M).differential z) = z.1.1 + M.differential z.2 := by
  rw [show (Cn i M).differential z = _ from cone_differential_apply (Gi (JI i) M) z]
  exact congrArg (· + M.differential z.2) (Gi_apply (JI i) M z.1)

/-- a cocycle of the cone is given by its second component -/
theorem coc_ext (i : Q) (M : Mdl (gam Q)) {z z' : Cn i M} (hz : (Cn i M).differential z = 0) (hz' : (Cn i M).differential z' = 0) (e : sndC i M z = sndC i M z') : z = z' := by
  have h1 := (sndC_d i M z).symm.trans (congrArg (sndC i M) hz)
  have h2 := (sndC_d i M z').symm.trans (congrArg (sndC i M) hz')
  have e' : (show GM (JI i) M × M from z).2 = (show GM (JI i) M × M from z').2 := e
  refine Prod.ext (Subtype.ext ?_) e'
  rw [e'] at h1
  exact add_right_cancel (h1.trans h2.symm)

/-- the value of `κ_n(x)` on the generator has the second component `-(-1)^n x` -/
theorem kap_x0 {i : Q} {M : Mdl (gam Q)} {n : ℤ} {x : M} (hx : BXn i M n x) {b : Cl ((Sm i).shift n) (GM (JI i) M)} {g : Cl (h := gam Q) (S1 i n) (Cn i M)}
    (hg : ∀ s : Im i × Pm i, closedHom g s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M)) : sndC i M (closedHom g (x0 i)) = -(sgT n • x) := by
  have h1 := congrArg (sndC i M) (hg ((0, ⟨ei i, ei_mul i⟩) : Im i × Pm i))
  refine h1.trans ?_
  show -(n.negOnePow • op (ei i) • x) = _
  rw [hx.2.1, sgT_smul]

/-- the classes of the `κ(x p)` on the generators are a basis of the cohomology of the cone, so the sum of the maps `κ(x p)` is an isomorphism -/
theorem ho_iso (i : Q) (M : Mdl (gam Q)) (hC : KProj (gam Q) (Hof (Cn i M))) {J : Type} [Fintype J] (n : J → ℤ) (x : J → M) (hx : ∀ p, BXn i M (n p) (x p))
    (span : ∀ m : M, M.differential m ∈ UJ (JI i) M → ∃ c : J → ℂ, InB i M (m - ∑ p, c p • x p)) (ind : ∀ c : J → ℂ, InB i M (∑ p, c p • x p) → ∀ p, c p = 0)
    (K : ∀ p, Cl (h := gam Q) (S1 i (n p)) (Cn i M)) (hK : ∀ p, sndC i M (closedHom (K p) (x0 i)) = -(sgT (n p) • x p))
    (X : Mdl (gam Q)) (hX : KProj (gam Q) (Hof X)) (ι : ∀ p, Hof (S1 i (n p)) ⟶ Hof X) (π : ∀ p, Hof X ⟶ Hof (S1 i (n p))) (k : Hof X ⟶ Hof (Cn i M))
    (hs : ∑ p, π p ≫ ι p = 𝟙 (Hof X)) (hk : ∀ p, ι p ≫ k = Hm (K p)) : IsIso k := by
  have hv : ∀ p, (Cn i M).differential (closedHom (K p) (x0 i)) = 0 := fun p => by
    rw [differential_closedHom]; exact (congrArg (closedHom (K p)) (S1_cyc i (n p))).trans (map_zero _)
  have hsum : ∀ c : J → ℂ, sndC i M (∑ p, c p • closedHom (K p) (x0 i)) = ∑ p, (-(c p * sgT (n p))) • x p := fun c => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, hK, smul_neg, smul_smul, neg_smul]
  refine iso_crit (fun p => S1 i (n p)) (fun p => x0 i) (fun p => S1_cyc i (n p)) (fun p => S1_line i (n p)) X (Cn i M) hX hC ι π k hs (fun p => closedHom (K p) (x0 i))
    (fun p => ⟨K p, (hk p).symm, 0, by rw [map_zero, add_zero]⟩) (fun z hz => ?_) fun c y hy p => ?_
  · have h1 := (sndC_d i M z).symm.trans (congrArg (sndC i M) hz)
    have h2 : M.differential (sndC i M z) ∈ UJ (JI i) M := by
      have h3 : M.differential (sndC i M z) = -(show GM (JI i) M × M from z).1.1 := eq_neg_of_add_eq_zero_right (h1.trans (map_zero _))
      rw [h3]; exact Submodule.neg_mem _ (show GM (JI i) M × M from z).1.2
    obtain ⟨c, a, ha, y, e⟩ := span _ h2
    refine ⟨fun p => -(c p * sgT (n p)), ((⟨a, ha⟩, y) : GM (JI i) M × M), coc_ext i M hz ?_ ?_⟩
    · rw [map_add, sq0, add_zero, map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [map_smul, hv, smul_zero]
    · rw [map_add, hsum, sndC_d]
      have h4 : ∑ p, (-(-(c p * sgT (n p)) * sgT (n p))) • x p = ∑ p, c p • x p := Finset.sum_congr rfl fun p _ => by
        rw [neg_mul, neg_neg, mul_assoc, sgT_sq, mul_one]
      rw [h4]
      show sndC i M z = _ + (a + M.differential y)
      rw [← e]; abel
  · have h1 := congrArg (sndC i M) hy
    rw [hsum, sndC_d] at h1
    have h2 := ind _ ⟨_, (show GM (JI i) M × M from y).1.2, _, h1⟩ p
    have h3 : c p * sgT (n p) = 0 := neg_eq_zero.1 h2
    rw [← mul_one (c p), ← sgT_sq (n p), ← mul_assoc, h3, zero_mul]

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- `κ` followed by the projection of the cone is `β[1]` -/
theorem kap_proj {i : Q} {M : Mdl (gam Q)} {n : ℤ} {x : M} {b : Cl ((Sm i).shift n) (GM (JI i) M)} {g : Cl (h := gam Q) (S1 i n) (Cn i M)}
    (hg : ∀ s : Im i × Pm i, closedHom g s = ((closedHom b s, -(n.negOnePow • op s.2.1 • x)) : GM (JI i) M × M)) :
    Hm (M := S1 i n) (N := Cn i M) g ≫ Hm (M := Cn i M) (N := (GM (JI i) M).shift 1) (coneProjection (Gi (JI i) M)) = (shiftFunctor (Ho (gam Q)) (1 : ℤ)).map (Hm (M := (Sm i).shift n) (N := GM (JI i) M) b) := by
  have h1 : (shiftFunctor (Ho (gam Q)) (1 : ℤ)).map (Hm (M := (Sm i).shift n) (N := GM (JI i) M) b) = Hm (M := S1 i n) (N := (GM (JI i) M).shift 1) ((closedShiftFunctor 1).map b) := homotopyShiftFunctor_map_quotient 1 b
  refine ((Hm_comp _ _).symm.trans (congrArg Hm (closedHom_ext fun s => ?_))).trans h1.symm
  have h2 := LinearMap.congr_fun (closedHom_comp g (coneProjection (Gi (JI i) M))) s
  have h3 := LinearMap.congr_fun (closedHom_closedShiftFunctor_map 1 b) s
  refine h2.trans (Eq.trans ?_ h3.symm)
  rw [LinearMap.comp_apply, closedHom_coneProjection]
  exact congrArg (fun t : GM (JI i) M × M => t.1) (hg s)

/-- the data of the triangle in the homotopy category: the bases, the maps into the cone, and the isomorphism from their sum -/
theorem ho_data (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (M : Mdl (gam Q)) (hf : FinCoh (gam Q) (Hof M)) (hk : KProj (gam Q) (Hof M)) (gf : FinCoh (gam Q) (Hof (GM (JI i) M)))
    (gk : KProj (gam Q) (Hof (GM (JI i) M))) :
    ∃ (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M))) (K : ∀ p : (Σ n : ℤ, Fin (d n)), Hof (S1 i p.1) ⟶ Hof (Cn i M)), {n | d n ≠ 0}.Finite ∧
      (∀ p, K p ≫ cpr (Gi (JI i) M) = -(shiftFunctor (Ho (gam Q)) (1 : ℤ)).map (B p.1 p.2)) ∧
      ∀ [Fintype (Σ n : ℤ, Fin (d n))] (X : Mdl (gam Q)) (_ : KProj (gam Q) (Hof X)) (ι : ∀ p : (Σ n : ℤ, Fin (d n)), Hof (S1 i p.1) ⟶ Hof X) (π : ∀ p : (Σ n : ℤ, Fin (d n)), Hof X ⟶ Hof (S1 i p.1)) (k : Hof X ⟶ Hof (Cn i M)),
        ∑ p, π p ≫ ι p = 𝟙 _ → (∀ p, ι p ≫ k = K p) → IsIso k := by
  have hbet : BetN i M := betN_of i hl hB M fun n => hP ⟨Hof (M.shift (-n)), fin_shift hf (-n), kproj_shift hk (-n)⟩
  obtain ⟨d, B, x, hd, hx, hsi⟩ := hF i M hbet (cone_fin (Gi (JI i) M) gf hf)
  have hC : KProj (gam Q) (Hof (Cn i M)) := kproj_cone (Gi (JI i) M) gk hk
  choose hbx bc hbc hbB using hx
  choose K hK using fun p : (Σ n : ℤ, Fin (d n)) => kap i M p.1 (x p.1 p.2) (hbx p.1 p.2) (bc p.1 p.2) (hbc p.1 p.2)
  refine ⟨d, B, fun p => Hm (M := S1 i p.1) (N := Cn i M) (K p), hd, fun p => ?_, ?_⟩
  · have e1 := kap_proj (hK p)
    rw [hbB] at e1
    exact (comp_cpr (Gi (JI i) M) (P := S1 i p.1) (Hm (M := S1 i p.1) (N := Cn i M) (K p))).trans (congrArg Neg.neg e1)
  · intro _ X hX ι π k hs hk'
    exact ho_iso i M hC (fun p : (Σ n : ℤ, Fin (d n)) => p.1) (fun p => x p.1 p.2) (fun p => hbx p.1 p.2) hsi.1 hsi.2 K (fun p => kap_x0 (hbx p.1 p.2) (hK p)) X hX ι π k hs hk'

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the data of the triangle in the homotopy category, as one statement -/
theorem ho_clause (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (M : Mdl (gam Q)) (hf : FinCoh (gam Q) (Hof M)) (hk : KProj (gam Q) (Hof M)) (gf : FinCoh (gam Q) (Hof (GM (JI i) M)))
    (gk : KProj (gam Q) (Hof (GM (JI i) M))) : HoClause (KProj (gam Q)) (Hof (Sm i)) (Hof M) (Hof (GM (JI i) M)) (Hm (Gi (JI i) M)) := by
  obtain ⟨d, B, K, hd, hK, hi⟩ := ho_data i hl hB hP hF M hf hk gf gk
  exact hoClause_of (h := gam Q) (Sm i) (GM (JI i) M) M (Gi (JI i) M) d B K hd hK hi

/-- the last clause of `IsTwist` for one map `E → F` that is `E ≅ F J → F` -/
theorem clause_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (E F : DQ Q) (u : E.obj ≅ (GI i).obj F.obj) (η : E ⟶ F) (hη : (inD Q).map η = u.hom ≫ (Gη (gam Q) (JI i)).app F.obj) :
    ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ ((So Q i)⟦n⟧ ⟶ E)) (X : DQ Q) (ι : ∀ p : Σ n : ℤ, Fin (d n), (So Q i)⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η δ ∈ distTriang (DQ Q) := by
  have hG : (FinCoh (gam Q) ⊓ KProj (gam Q)) (Hof (GM (JI i) F.obj.obj)) := (FinCoh (gam Q) ⊓ KProj (gam Q)).prop_of_iso u E.property
  have h := ho_clause i hl hB hP hF F.obj.obj F.property.1 F.property.2 hG.1 hG.2
  refine lift_clause2 (inD Q) (KProj (gam Q)) (fun X => X.property.2) (So Q i) E F η (S' := Hof (Sm i)) (Y := Hof F.obj.obj) (N := Hof (GM (JI i) F.obj.obj)) rfl u (Hm (Gi (JI i) F.obj.obj)) rfl ?_ h
  exact (Category.comp_id _).trans hη

/-- **STEP 9 (b).** Each triangulated and linear quasi-inverse of `M ↦ M J` on `D` is the spherical twist in `S_i`. -/
theorem isTwist_So (i : Q) (hl : IsEmpty (i ⟶ i)) (hB : BASIS Q) (hP : FFPD i) (hF : FAM Q) (Φ : DQ Q ⥤ DQ Q) (hΦ : IsQInv i Φ) : IsTwist (So Q i) Φ := by
  obtain ⟨h1, h2, h3, ⟨u⟩⟩ := hΦ
  refine ⟨h1, h2, h3, etaOf (inD Q) (GI i) (Gη (gam Q) (JI i)) Φ u, fun E => ?_⟩
  exact clause_of i hl hB hP hF E (Φ.obj E) (isoOf (inD Q) (GI i) Φ u E) _ (etaOf_map (inD Q) (GI i) (Gη (gam Q) (JI i)) Φ u E)

end Quiver

end SIMPLESN.TW

end

section

namespace SIMPLESN.TW.GP

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra DN TWIST GSI

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the sign `z = (-1)^(1-N)`, the sign of the degree of `t_i`, as an integer: `1` for `N` odd, `-1` for `N` even -/
def zN : ℤ := (((1 - NN : ℤ).negOnePow : ℤˣ) : ℤ)

theorem zz : zN * zN = 1 := by unfold zN; rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem zN_shift {X : Type*} [AddCommGroup X] (x : X) : ((NN - 1 : ℤ).negOnePow : ℤˣ) • x = zN • x := by
  unfold zN; rw [Units.smul_def, show (NN - 1 : ℤ) = -(1 - NN) by ring, Int.negOnePow_neg]

theorem z_can {X : Type*} [AddCommGroup X] (x : X) : zN • zN • x = x := by rw [smul_smul, zz, one_smul]

/-- the values on the arrows: `t_v ↦ e_i e_v`, and 0 on the double arrows -/
noncomputable def nt (i : Q) : ∀ j k : GinzburgQuiver Q, (j ⟶ k) → Gm Q
  | _, _, .double _ => 0
  | _, _, .loop v => ei i * ei v

theorem nt_mem (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), nt i j k e ∈ Gr Q (dgN (Q := Q) e + (NN - 1))
  | _, _, .double _ => Submodule.zero_mem _
  | _, _, .loop v => by
    have h := SetLike.mul_mem_graded (ei_mem i) (ei_mem v)
    rw [dgN_loop v, show (1 - NN + (NN - 1) : ℤ) = 0 + 0 by ring]
    exact h

theorem nt_r (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), nt i j k e * ei (Q := Q) j = nt i j k e
  | _, _, .double _ => zero_mul _
  | _, _, .loop v => by
    show ei i * ei v * ei v = ei i * ei v
    rw [mul_assoc, ei_mul]

theorem nt_l (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), ei i * nt i j k e = nt i j k e
  | _, _, .double _ => mul_zero _
  | _, _, .loop v => by
    show ei i * (ei i * ei v) = ei i * ei v
    rw [← mul_assoc, ei_mul]

theorem nt_dmul (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q), dG Q (nt i j k e * b) = nt i j k e * dG Q b
  | _, _, .double _, b => by
    show dG Q (0 * b) = 0 * dG Q b
    rw [zero_mul, zero_mul, map_zero]
  | _, _, .loop v, b => by
    show dG Q (ei i * ei v * b) = ei i * ei v * dG Q b
    rw [mul_assoc, d_ei_mul, d_ei_mul, mul_assoc]

theorem nt_sgn (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q), ((dgN (Q := Q) e).negOnePow : ℤˣ) • (nt i j k e * b) = zN • (nt i j k e * b)
  | _, _, .double _, b => by
    show _ • ((0 : Gm Q) * b) = zN • ((0 : Gm Q) * b)
    rw [zero_mul, Units.smul_def, zsmul_zero, zsmul_zero]
  | _, _, .loop v, b => by
    rw [dgN_loop v, Units.smul_def]; rfl

/-- the coefficient of `t_i`: the linear map with `t_v b ↦ e_i e_v b` and `c b ↦ 0` for the double arrows `c` -/
noncomputable def kap (i : Q) : Gm Q →ₗ[ℂ] Gm Q := Kf (N := reg (gam Q)) (nt i)

theorem kap_arrow (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q) : kap i (ofArrow e * b) = nt i j k e * b := by
  refine (Kf_arrow (N := reg (gam Q)) (nt i) e b).trans ?_
  show nt i j k e * (ei (Q := Q) j * b) = _
  rw [← mul_assoc, nt_r]

theorem kap_arrow1 (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) : kap i (ofArrow e) = nt i j k e := by
  have := kap_arrow i e 1
  rwa [mul_one, mul_one] at this

/-- (a) right linear on the right ideal of the arrows -/
theorem kap_mul (i : Q) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) (b : Gm Q) : kap i (x * b) = kap i x * b := Kf_smul (N := reg (gam Q)) (nt i) hx b

/-- (b) degree `N - 1` -/
theorem kap_mem (i : Q) {p : ℤ} {x : Gm Q} (hx : x ∈ Gr Q p) : kap i x ∈ Gr Q (p + (NN - 1)) := by
  have h1 := Kf_mem (N := (reg (gam Q)).shift NN) (nt i) (fun j k e => by
    rw [shift_grading]
    have := nt_mem i e
    rwa [show dgN (Q := Q) e + (NN - 1) = dgN (Q := Q) e - 1 + NN by ring] at this) hx
  rw [shift_grading, show p + -1 + NN = p + (NN - 1) by ring] at h1
  exact h1

/-- (c) the values are in `e_i Γ` -/
theorem kap_l (i : Q) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) : ei i * kap i x = kap i x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, k, e, rfl⟩ := hx; rw [kap_arrow1, nt_l]
  | zero => rw [map_zero, mul_zero]
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy]
  | smul c x hx' hx =>
    show ei i * kap i (x * c.unop) = kap i (x * c.unop)
    rw [kap_mul i hx', ← mul_assoc, hx]

theorem Z0_le : Submodule.span (Gm Q)ᵐᵒᵖ (Z0 (Q := Q)) ≤ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q) :=
  Submodule.span_mono fun _ ⟨j, k, e, h, _⟩ => ⟨j, k, e, h⟩

/-- (d) `d t_v` has no coefficient at `t_i`: the degree is 1 -/
theorem kap_d_arrow (i : Q) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), kap i (dG Q (ofArrow e)) = 0
  | _, _, .double a => (congrArg _ (d_double a)).trans (map_zero _)
  | _, _, .loop v => gr_pos (p := 1 - NN + 1 + (NN - 1)) (by have := hNN; omega) (kap_mem i ((gam Q).map_mem (loop_mem v)))

/-- (e) at `e b` for an arrow `e` -/
theorem kap_d_mul (i : Q) {j k : GinzburgQuiver Q} (e : j ⟶ k) (b : Gm Q) : kap i (dG Q (ofArrow e * b)) = zN • dG Q (nt i j k e * b) := by
  have h1 := (gam Q).leibniz (ofArrow_mem_gradeBy (k := ℂ) (dgN (Q := Q)) e) b
  have h2 : kap i (dG Q (ofArrow e) * b) = 0 := by
    rw [kap_mul i (Z0_le (d_arrow_mem e)), kap_d_arrow, zero_mul]
  have h3 : ∀ (s : ℤˣ) (x : Gm Q), kap i (s • x) = s • kap i x := fun s x => by rw [Units.smul_def, Units.smul_def, map_zsmul]
  rw [h1, map_add, h2, zero_add, h3, kap_arrow, nt_sgn, nt_dmul]

/-- (e) `κ(dx) = z dκ(x)`: the coefficient has the degree `N - 1` -/
theorem kap_d (i : Q) {x : Gm Q} (hx : x ∈ Submodule.span (Gm Q)ᵐᵒᵖ (Ar Q)) : kap i (dG Q x) = zN • dG Q (kap i x) := by
  have h : ∀ b, kap i (dG Q (x * b)) = zN • dG Q (kap i (x * b)) := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, k, e, rfl⟩ := hx; intro b; rw [kap_d_mul, kap_arrow]
    | zero => intro b; rw [zero_mul, map_zero, map_zero, map_zero, zsmul_zero]
    | add x y _ _ hx hy => intro b; rw [add_mul, map_add, map_add, map_add, map_add, hx, hy, smul_add]
    | smul c x _ hx => intro b; show kap i (dG Q (x * c.unop * b)) = zN • dG Q (kap i (x * c.unop * b)); rw [mul_assoc, hx]
  have := h 1
  rwa [mul_one] at this

/-- the loop `t_i` -/
noncomputable abbrev tl (i : Q) : Gm Q := ofArrow (GinzburgHom.loop i)

theorem kap_t (i : Q) (b : Gm Q) : kap i (tl i * b) = ei i * b := by
  rw [kap_arrow]
  show ei i * ei i * b = _
  rw [ei_mul]

theorem kap_dt (i : Q) (b : Gm Q) : kap i (dG Q (tl i) * b) = 0 := by
  rw [kap_mul i (Z0_le (d_arrow_mem _)), kap_d_arrow, zero_mul]

end Quiver

end SIMPLESN.TW.GP

end

section

namespace SIMPLESN.TW.GP

open CategoryTheory TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST DN GSI

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem d_tl_mul (i : Q) (b : Gm Q) : dG Q (tl i * b) = dG Q (tl i) * b + zN • (tl i * dG Q b) := by
  have h1 := (gam Q).leibniz (loop_mem i) b
  rw [Units.smul_def] at h1
  exact h1

/-- `t_i` as an element of `I_i` -/
noncomputable def tI (i : Q) : Im i := ⟨tl i, arrow_l i _ rfl, eps_arrow i _⟩

/-- the element `(t_i, 0)` of `S_i` -/
noncomputable def T3 (i : Q) : Sm i := ((tI i, 0) : Im i × Pm i)

/-- the class `(-d t_i, t_i)` of `S_i J`: it is `D (t_i, 0)`, and `(t_i, 0)` is not in `S_i J` -/
noncomputable def X2 (i : Q) : Sm i := (Sm i).differential (T3 i)

theorem T3_mem (i : Q) : T3 i ∈ (Sm i).grading (-NN) := by
  rw [cone_grading, show -NN + 1 = 1 - NN by ring]
  exact ⟨loop_mem i, Submodule.zero_mem _⟩

theorem X2_mem (i : Q) : X2 i ∈ (Sm i).grading (1 - NN) := by
  have h : (Sm i).differential (T3 i) ∈ (Sm i).grading (-NN + 1) := (Sm i).isCurvedDGRightModule.isHomogeneous.map_mem (x := T3 i) (T3_mem i)
  rw [show (-NN + 1 : ℤ) = 1 - NN by ring] at h
  exact h

theorem X2_d (i : Q) : (Sm i).differential (X2 i) = 0 := sq0 _ _

theorem X2_1 (i : Q) : (X2 i : Im i × Pm i).1.1 = -dG Q (tl i) :=
  congrArg (fun y : Im i × Pm i => y.1.1) (Sm_d i (tI i) 0)

theorem X2_2 (i : Q) : (X2 i : Im i × Pm i).2.1 = tl i := by
  refine (congrArg (fun y : Im i × Pm i => y.2.1) (Sm_d i (tI i) 0)).trans ?_
  show (closedHom (incl i) (tI i)).1 + dG Q 0 = _
  rw [incl_apply, map_zero, add_zero]; rfl

/-- step 2 (a): the two functionals that are 0 on `S_i J` -/
theorem U_eps (i : Q) {y : Sm i} (hy : y ∈ UJ (JI i) (Sm i)) : eps i (kap i (y : Im i × Pm i).1.1) = 0 ∧ eps i (y : Im i × Pm i).2.1 = 0 := by
  refine UJ_ind (JI i) (Sm i) (p := fun y => eps i (kap i (y : Im i × Pm i).1.1) = 0 ∧ eps i (y : Im i × Pm i).2.1 = 0) ?_ ?_ ?_ hy
  · intro a ha x
    have h1 : eps i a = 0 := ha
    show eps i (kap i ((x : Im i × Pm i).1.1 * a)) = 0 ∧ eps i ((x : Im i × Pm i).2.1 * a) = 0
    rw [kap_mul i (IU_le i (x : Im i × Pm i).1.2), map_mul, map_mul, h1, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  · show eps i (kap i 0) = 0 ∧ eps i 0 = 0
    rw [map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · intro x y hx hy
    show eps i (kap i ((x : Im i × Pm i).1.1 + (y : Im i × Pm i).1.1)) = 0 ∧ eps i ((x : Im i × Pm i).2.1 + (y : Im i × Pm i).2.1) = 0
    rw [map_add, map_add, map_add, hx.1, hy.1, hx.2, hy.2, add_zero]
    exact ⟨rfl, rfl⟩

/-- the map `u ↦ u - t_i κ(u)` of `I_i` -/
noncomputable def rho (i : Q) : IU i →ₗ[(Gm Q)ᵐᵒᵖ] IU i where
  toFun u := ⟨u.1 - tl i * kap i u.1, by
    refine ⟨?_, ?_⟩
    · rw [mul_sub, ← mul_assoc, u.2.1, arrow_l i _ rfl]
    · rw [map_sub, map_mul, u.2.2, eps_arrow, zero_mul, sub_zero]⟩
  map_add' u v := Subtype.ext (by
    show u.1 + v.1 - tl i * kap i (u.1 + v.1) = u.1 - tl i * kap i u.1 + (v.1 - tl i * kap i v.1)
    rw [map_add, mul_add]; abel)
  map_smul' c u := Subtype.ext (by
    show u.1 * c.unop - tl i * kap i (u.1 * c.unop) = (u.1 - tl i * kap i u.1) * c.unop
    rw [kap_mul i (IU_le i u.2), sub_mul, mul_assoc])

theorem rho_apply (i : Q) (u : IU i) : (rho i u).1 = u.1 - tl i * kap i u.1 := rfl

/-- step 2 (b) at an arrow into `i`; here "no loop at `i`" is used -/
theorem rho_arrow (i : Q) (hl : IsEmpty (i ⟶ i)) : ∀ {j k : GinzburgQuiver Q} (e : j ⟶ k), k = i → (((rho i (xe i e), 0) : Im i × Pm i) : Sm i) ∈ UJ (JI i) (Sm i)
  | j, k, .double a, hk => by
    have hj : i ≠ j := by
      rintro rfl
      subst hk
      rcases a with a | a <;> exact hl.elim a
    have h1 : ei i * (ofArrow (GinzburgHom.double a) : Gm Q) = ofArrow (GinzburgHom.double a) := arrow_l i (GinzburgHom.double a) hk
    have h2 : (rho i (xe i (GinzburgHom.double a))).1 = ofArrow (GinzburgHom.double a) := by
      rw [rho_apply]
      show ei i * ofArrow (GinzburgHom.double a) - tl i * kap i (ei i * ofArrow (GinzburgHom.double a)) = _
      rw [h1, kap_arrow1]
      show _ - tl i * 0 = _
      rw [mul_zero, sub_zero]
    have h3 := UJ_mk (JI i) (Sm i) (a := ei (Q := Q) j) (eps_ne hj) ((rho i (xe i (GinzburgHom.double a)), 0) : Im i × Pm i)
    have h4 : (op (ei (Q := Q) j) • (((rho i (xe i (GinzburgHom.double a)), 0) : Im i × Pm i) : Sm i) : Sm i) = ((rho i (xe i (GinzburgHom.double a)), 0) : Im i × Pm i) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (rho i (xe i (GinzburgHom.double a))).1 * ei (Q := Q) j = (rho i (xe i (GinzburgHom.double a))).1
        rw [h2]; exact arrow_r _
      · exact zero_mul _
    rwa [h4] at h3
  | _, _, .loop v, hk => by
    have hv : v = i := hk
    subst hv
    have h1 : rho v (xe v (GinzburgHom.loop v)) = 0 := Subtype.ext (by
      rw [rho_apply]
      show ei v * tl v - tl v * kap v (ei v * tl v) = 0
      rw [arrow_l v _ rfl, kap_arrow1]
      show tl v - tl v * (ei v * ei v) = 0
      rw [ei_mul]
      exact sub_eq_zero.2 (arrow_r _).symm)
    rw [h1]
    exact Submodule.zero_mem (UJ (JI v) (Sm v))

/-- step 2 (b): `(u - t_i κ(u), 0)` is in `S_i J` -/
theorem rho_mem (i : Q) (hl : IsEmpty (i ⟶ i)) (u : IU i) : (((rho i u, 0) : Im i × Pm i) : Sm i) ∈ UJ (JI i) (Sm i) := by
  let F : IU i →ₗ[(Gm Q)ᵐᵒᵖ] (Sm i ⧸ UJ (JI i) (Sm i)) := (UJ (JI i) (Sm i)).mkQ.comp ((LinearMap.inl (Gm Q)ᵐᵒᵖ (Im i) (Pm i)).comp (rho i))
  have h1 : F u = 0 := by
    refine I_ext i F (T := Ar Q) ?_ u (IU_le i u.2)
    rintro _ ⟨j, k, e, rfl⟩
    refine ⟨(xe i e).2, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
    by_cases hk : k = i
    · exact rho_arrow i hl e hk
    · have h2 : xe i e = 0 := Subtype.ext (arrow_l0 i e hk)
      show (((rho i (xe i e), 0) : Im i × Pm i) : Sm i) ∈ _
      rw [h2, map_zero]
      exact Submodule.zero_mem (UJ (JI i) (Sm i))
  exact (Submodule.Quotient.mk_eq_zero _).1 h1

/-- the element `(w, u)` of `S_i` -/
def mkS (i : Q) (w : Im i) (u : Pm i) : Sm i := ((w, u) : Im i × Pm i)

/-- step 2 (c): the class `(-d t_i, t_i)` is in `S_i J` -/
theorem X2_U (i : Q) (hl : IsEmpty (i ⟶ i)) : X2 i ∈ UJ (JI i) (Sm i) := by
  let dt : IU i := (Im i).differential (tI i)
  have h0 : dt.1 = dG Q (tl i) := rfl
  have h1 := rho_mem i hl (-dt)
  have h2 := UJ_mk (JI i) (Sm i) (a := tl i) (eps_arrow i _) (x0 i)
  have h3 : X2 i = mkS i (rho i (-dt)) 0 + op (tl i) • x0 i := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine (X2_1 i).trans ?_
      show _ = -dt.1 - tl i * kap i (-dt.1) + 0 * tl i
      have := kap_dt i 1
      rw [mul_one] at this
      rw [map_neg, h0, this, neg_zero, mul_zero, sub_zero, zero_mul, add_zero]
    · refine (X2_2 i).trans ?_
      show _ = 0 + ei i * tl i
      rw [zero_add, arrow_l i _ rfl]
  rw [h3]
  exact Submodule.add_mem _ h1 h2

/-- `φ₀(w, u) = (t_i, 0) w + (-d t_i, t_i) u` -/
noncomputable def phiL (i : Q) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm i where
  toFun y := op (y : Im i × Pm i).1.1 • T3 i + op (y : Im i × Pm i).2.1 • X2 i
  map_add' x y := by
    show op ((x : Im i × Pm i).1.1 + (y : Im i × Pm i).1.1) • T3 i + op ((x : Im i × Pm i).2.1 + (y : Im i × Pm i).2.1) • X2 i = _
    rw [MulOpposite.op_add, MulOpposite.op_add, add_smul, add_smul]; abel
  map_smul' c y := by
    show op ((y : Im i × Pm i).1.1 * c.unop) • T3 i + op ((y : Im i × Pm i).2.1 * c.unop) • X2 i = c • (_ + _)
    rw [op_mul, op_mul, op_unop, mul_smul, mul_smul, smul_add]

theorem phiL_apply (i : Q) (y : Sm i) : phiL i y = op (y : Im i × Pm i).1.1 • T3 i + op (y : Im i × Pm i).2.1 • X2 i := rfl

theorem phiL_1 (i : Q) (y : Sm i) : (phiL i y : Im i × Pm i).1.1 = tl i * (y : Im i × Pm i).1.1 - dG Q (tl i) * (y : Im i × Pm i).2.1 := by
  show tl i * (y : Im i × Pm i).1.1 + (X2 i : Im i × Pm i).1.1 * (y : Im i × Pm i).2.1 = _
  rw [X2_1, neg_mul, sub_eq_add_neg]

theorem phiL_2 (i : Q) (y : Sm i) : (phiL i y : Im i × Pm i).2.1 = tl i * (y : Im i × Pm i).2.1 := by
  show 0 * (y : Im i × Pm i).1.1 + (X2 i : Im i × Pm i).2.1 * (y : Im i × Pm i).2.1 = _
  rw [X2_2, zero_mul, zero_add]

theorem phiL_U (i : Q) (hl : IsEmpty (i ⟶ i)) (y : Sm i) : phiL i y ∈ UJ (JI i) (Sm i) :=
  Submodule.add_mem _ (UJ_mk (JI i) (Sm i) (y : Im i × Pm i).1.2.2 _) (Submodule.smul_mem _ _ (X2_U i hl))

noncomputable def tau (i : Q) : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] Sm i where
  toFun y := ((zN • (y : Im i × Pm i).1, (y : Im i × Pm i).2) : Im i × Pm i)
  map_add' x y := Prod.ext (smul_add zN (x : Im i × Pm i).1 (y : Im i × Pm i).1) rfl
  map_smul' c y := Prod.ext (smul_comm zN c (y : Im i × Pm i).1) rfl

theorem zI (i : Q) (w : Im i) : (zN • w : Im i).1 = zN • w.1 := map_zsmul (Submodule.subtype (IU i)) zN w

theorem tau_1 (i : Q) (y : Sm i) : (tau i y : Im i × Pm i).1.1 = zN • (y : Im i × Pm i).1.1 := zI i _

theorem tau_2 (i : Q) (y : Sm i) : (tau i y : Im i × Pm i).2 = (y : Im i × Pm i).2 := rfl

theorem tau_tau (i : Q) (y : Sm i) : tau i (tau i y) = y := Prod.ext (z_can (y : Im i × Pm i).1) rfl

theorem tau_mem (i : Q) {p : ℤ} {y : Sm i} (hy : y ∈ (Sm i).grading p) : tau i y ∈ (Sm i).grading p := by
  rw [cone_grading] at hy ⊢
  exact ⟨zsmul_mem hy.1 zN, hy.2⟩

/-- the differential of `M[N-1]` is `z` times the one of `M` -/
theorem sh_d (M : Mdl (gam Q)) (x : M) : (M.shift (NN - 1)).differential x = zN • M.differential x := by
  rw [shift_differential_apply, zN_shift]

/-- a linear map with `d f = z f d` is a closed map from the shift by `N-1` -/
theorem to_sh {M N : Mdl (gam Q)} (f : M →ₗ[(Gm Q)ᵐᵒᵖ] N) (h : ∀ x, N.differential (f x) = zN • f (M.differential x)) (x : M) : N.differential (f x) = f ((M.shift (NN - 1)).differential x) := by
  rw [sh_d, map_zsmul]; exact h x

/-- a linear map with `d f = z f d` is a closed map to the shift by `N-1` -/
theorem of_sh {M N : Mdl (gam Q)} (f : N →ₗ[(Gm Q)ᵐᵒᵖ] M) (h : ∀ x, M.differential (f x) = zN • f (N.differential x)) (x : N) : (M.shift (NN - 1)).differential (f x) = f (N.differential x) := by
  rw [sh_d, h x, z_can]

/-- the closed map `M[N-1] → N'` of a linear map of degree `1 - N` with `d f = z f d` -/
noncomputable def mkTo {M N : Mdl (gam Q)} (f : M →ₗ[(Gm Q)ᵐᵒᵖ] N) (hm : ∀ p x, x ∈ M.grading (p + (NN - 1)) → f x ∈ N.grading p) (h : ∀ x, N.differential (f x) = zN • f (M.differential x)) : Cl (M.shift (NN - 1)) N :=
  closedHomOf (M := M.shift (NN - 1)) (N := N) f (fun p x hx => hm p x (by rw [shift_grading] at hx; exact hx)) (to_sh f h)

theorem mkTo_apply {M N : Mdl (gam Q)} (f : M →ₗ[(Gm Q)ᵐᵒᵖ] N) (hm) (h) (x : M) : closedHom (mkTo f hm h) x = f x :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := M.shift (NN - 1)) (N := N) _ _ _) x

/-- the closed map `N' → M[N-1]` of a linear map of degree `N - 1` with `d f = z f d` -/
noncomputable def mkOf {M N : Mdl (gam Q)} (f : N →ₗ[(Gm Q)ᵐᵒᵖ] M) (hm : ∀ p x, x ∈ N.grading p → f x ∈ M.grading (p + (NN - 1))) (h : ∀ x, M.differential (f x) = zN • f (N.differential x)) : Cl N (M.shift (NN - 1)) :=
  closedHomOf (M := N) (N := M.shift (NN - 1)) f (fun p x hx => by rw [shift_grading]; exact hm p x hx) (of_sh f h)

theorem mkOf_apply {M N : Mdl (gam Q)} (f : N →ₗ[(Gm Q)ᵐᵒᵖ] M) (hm) (h) (x : N) : closedHom (mkOf f hm h) x = f x :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := N) (N := M.shift (NN - 1)) _ _ _) x

/-- `D (φ₀ τ y) = z φ₀ τ (D y)` -/
theorem phiL_d (i : Q) (y : Sm i) : (Sm i).differential (phiL i (tau i y)) = zN • phiL i (tau i ((Sm i).differential y)) := by
  have h1 := (Sm i).isCurvedDGRightModule.leibniz (T3_mem i) (tau i y : Im i × Pm i).1.1
  have h2 := (Sm i).isCurvedDGRightModule.leibniz (X2_mem i) (y : Im i × Pm i).2.1
  have s1 : ((-NN : ℤ).negOnePow : ℤˣ) = -(1 - NN : ℤ).negOnePow := by rw [show (-NN : ℤ) = 1 - NN - 1 by ring, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  have e1 : ((Sm i).differential y : Im i × Pm i).1.1 = -dG Q (y : Im i × Pm i).1.1 := congrArg (fun z : Im i × Pm i => z.1.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)
  have e2 : ((Sm i).differential y : Im i × Pm i).2.1 = (y : Im i × Pm i).1.1 + dG Q (y : Im i × Pm i).2.1 := by
    refine (congrArg (fun z : Im i × Pm i => z.2.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)).trans ?_
    show (closedHom (incl i) _).1 + _ = _
    rw [incl_apply]; rfl
  have z1 : ∀ x : Sm i, ((1 - NN : ℤ).negOnePow : ℤˣ) • x = zN • x := fun x => Units.smul_def _ _
  have z2 : ∀ (a : Gm Q) (x : Sm i), op (zN • a) • x = zN • op a • x := fun a x => by rw [MulOpposite.op_smul, smul_assoc]
  rw [s1, tau_1, map_zsmul, z2, z2, z2] at h1
  rw [X2_d, smul_zero, zero_add, z1] at h2
  rw [Units.neg_smul, z1, z_can] at h1
  rw [phiL_apply, phiL_apply, map_add, tau_1, tau_1, tau_2, tau_2, z2, h1, h2, e1, e2, smul_neg, MulOpposite.op_neg, neg_smul, z2, MulOpposite.op_add, add_smul, smul_add, smul_add, smul_neg, z_can]
  show zN • op _ • X2 i + _ + _ = _
  abel

end Quiver

end SIMPLESN.TW.GP

end

section

namespace SIMPLESN.TW.GP

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST DN GSI

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Main

variable (i : Q) (hl : IsEmpty (i ⟶ i))

/-- `φ` as a linear map -/
noncomputable def phiU : Sm i →ₗ[(Gm Q)ᵐᵒᵖ] GM (JI i) (Sm i) := LinearMap.codRestrict (UJ (JI i) (Sm i)) ((phiL i).comp (tau i)) (fun y => phiL_U i hl (tau i y))

theorem phiU_d (x : Sm i) : (GM (JI i) (Sm i)).differential (phiU i hl x) = zN • phiU i hl ((Sm i).differential x) :=
  Subtype.ext ((phiL_d i x).trans (map_zsmul (Submodule.subtype (UJ (JI i) (Sm i))) zN (phiU i hl ((Sm i).differential x))).symm)

theorem phiU_mem (p : ℤ) (x : Sm i) (hx : x ∈ (Sm i).grading (p + (NN - 1))) : phiU i hl x ∈ (GM (JI i) (Sm i)).grading p := by
  have hx := tau_mem i hx
  rw [cone_grading] at hx
  show phiL i (tau i x) ∈ (Sm i).grading p
  exact Submodule.add_mem _ (act_mem (Sm i) (p := p + (NN - 1) + 1) (by ring) hx.1 (T3_mem i)) (act_mem (Sm i) (p := p + (NN - 1)) (by ring) hx.2 (X2_mem i))

/-- `φ = φ₀ τ : S_i[N-1] → S_i J`, `φ(w, u) = (z t_i w - (d t_i) u, t_i u)` -/
noncomputable def phi : Cl ((Sm i).shift (NN - 1)) (GM (JI i) (Sm i)) :=
  mkTo (phiU i hl) (phiU_mem i hl) (phiU_d i hl)

theorem phi_apply (x : Sm i) : (closedHom (phi i hl) x : UJ (JI i) (Sm i)).1 = phiL i (tau i x) :=
  congrArg Subtype.val (mkTo_apply (phiU i hl) (phiU_mem i hl) (phiU_d i hl) x)

/-- the second component of an element of `S_i J`, as an element of `I_i` -/
noncomputable def sI (x : UJ (JI i) (Sm i)) : IU i := ⟨(x.1 : Im i × Pm i).2.1, (x.1 : Im i × Pm i).2.2, (U_eps i x.2).2⟩

/-- `ψ₀(w, u) = (κ(w), κ(u))` -/
noncomputable def psiL : UJ (JI i) (Sm i) →ₗ[(Gm Q)ᵐᵒᵖ] Sm i where
  toFun x := ((⟨kap i (x.1 : Im i × Pm i).1.1, kap_l i (IU_le i (x.1 : Im i × Pm i).1.2), (U_eps i x.2).1⟩, ⟨kap i (x.1 : Im i × Pm i).2.1, kap_l i (IU_le i (sI i x).2)⟩) : Im i × Pm i)
  map_add' x y := Prod.ext (Subtype.ext (map_add (kap i) _ _)) (Subtype.ext (map_add (kap i) _ _))
  map_smul' c x := Prod.ext (Subtype.ext (kap_mul i (IU_le i (x.1 : Im i × Pm i).1.2) c.unop)) (Subtype.ext (kap_mul i (IU_le i (sI i x).2) c.unop))

theorem Sd_1 (y : Sm i) : ((Sm i).differential y : Im i × Pm i).1.1 = -dG Q (y : Im i × Pm i).1.1 :=
  congrArg (fun z : Im i × Pm i => z.1.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)

theorem Sd_2 (y : Sm i) : ((Sm i).differential y : Im i × Pm i).2.1 = (y : Im i × Pm i).1.1 + dG Q (y : Im i × Pm i).2.1 := by
  refine (congrArg (fun z : Im i × Pm i => z.2.1) (Sm_d i (y : Im i × Pm i).1 (y : Im i × Pm i).2)).trans ?_
  show (closedHom (incl i) _).1 + _ = _
  rw [incl_apply]; rfl

/-- `D (τ ψ₀ x) = z τ ψ₀ (D x)` -/
theorem psiL_d (x : UJ (JI i) (Sm i)) : (Sm i).differential (tau i (psiL i x)) = zN • tau i (psiL i ((GM (JI i) (Sm i)).differential x)) := by
  have h1 := kap_d i (IU_le i (x.1 : Im i × Pm i).1.2)
  have h2 := kap_d i (IU_le i (sI i x).2)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [Sd_1, tau_1]
    refine Eq.trans ?_ (zI i _).symm
    rw [tau_1]
    show -dG Q (zN • kap i (x.1 : Im i × Pm i).1.1) = zN • zN • kap i ((Sm i).differential x.1 : Im i × Pm i).1.1
    rw [Sd_1, map_neg, h1, z_can, map_zsmul]
  · rw [Sd_2, tau_1, tau_2]
    refine Eq.trans ?_ (map_zsmul (Submodule.subtype (PU i)) zN _).symm
    show zN • kap i (x.1 : Im i × Pm i).1.1 + dG Q (kap i (x.1 : Im i × Pm i).2.1) = zN • kap i ((Sm i).differential x.1 : Im i × Pm i).2.1
    rw [Sd_2, map_add, show kap i (dG Q (x.1 : Im i × Pm i).2.1) = zN • dG Q (kap i (x.1 : Im i × Pm i).2.1) from h2, smul_add, z_can]

/-- `ψ` as a linear map -/
noncomputable def psiU : GM (JI i) (Sm i) →ₗ[(Gm Q)ᵐᵒᵖ] Sm i := (tau i).comp (psiL i)

theorem psiU_mem (p : ℤ) (x : UJ (JI i) (Sm i)) (h1 : x.1 ∈ (Sm i).grading p) : psiU i x ∈ (Sm i).grading (p + (NN - 1)) := by
  rw [cone_grading] at h1
  refine tau_mem i ?_
  rw [cone_grading]
  have h2 := kap_mem i (p := p + 1) (x := (x.1 : Im i × Pm i).1.1) h1.1
  rw [show p + 1 + (NN - 1) = p + (NN - 1) + 1 by ring] at h2
  exact ⟨h2, kap_mem i (p := p) (x := (x.1 : Im i × Pm i).2.1) h1.2⟩

/-- `ψ = τ ψ₀ : S_i J → S_i[N-1]`, `ψ(w, u) = (z κ(w), κ(u))` -/
noncomputable def psi : Cl (GM (JI i) (Sm i)) ((Sm i).shift (NN - 1)) :=
  mkOf (psiU i) (psiU_mem i) (psiL_d i)

theorem psi_apply (x : UJ (JI i) (Sm i)) : closedHom (psi i) x = tau i (psiL i x) := mkOf_apply (psiU i) (psiU_mem i) (psiL_d i) x

/-- `ψ φ = 1` -/
theorem psi_phi (y : Sm i) : closedHom (psi i) (closedHom (phi i hl) y) = y := by
  refine (psi_apply i _).trans (Eq.trans (congrArg (tau i) ?_) (tau_tau i y))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show kap i ((closedHom (phi i hl) y : UJ (JI i) (Sm i)).1 : Im i × Pm i).1.1 = _
    rw [phi_apply, phiL_1, map_sub, kap_t, kap_dt, sub_zero]; exact (tau i y : Im i × Pm i).1.2.1
  · show kap i ((closedHom (phi i hl) y : UJ (JI i) (Sm i)).1 : Im i × Pm i).2.1 = _
    rw [phi_apply, phiL_2, kap_t]; exact (y : Im i × Pm i).2.2

/-- the homotopy `k(w, u) = (u - t_i κ(u), 0)` -/
noncomputable def kL : UJ (JI i) (Sm i) →ₗ[(Gm Q)ᵐᵒᵖ] UJ (JI i) (Sm i) where
  toFun x := ⟨((rho i (sI i x), 0) : Im i × Pm i), rho_mem i hl _⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add (rho i) (sI i x) (sI i y)) (add_zero _).symm)
  map_smul' c x := Subtype.ext (Prod.ext (map_smul (rho i) c (sI i x)) (smul_zero _).symm)

noncomputable def kC : Cm (GM (JI i) (Sm i)) (GM (JI i) (Sm i)) :=
  ⟨kL i hl, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => by
    have h1 : x.1 ∈ (Sm i).grading p := hx
    rw [cone_grading] at h1
    show (((rho i (sI i x), 0) : Im i × Pm i) : Sm i) ∈ (Sm i).grading (p + -1)
    rw [cone_grading]
    refine ⟨?_, Submodule.zero_mem _⟩
    have h2 : (x.1 : Im i × Pm i).2.1 ∈ Gr Q p := h1.2
    have h3 := SetLike.mul_mem_graded (loop_mem i) (kap_mem i h2)
    rw [show 1 - NN + (p + (NN - 1)) = p by ring] at h3
    show (rho i (sI i x)).1 ∈ Gr Q (p + -1 + 1)
    rw [show p + -1 + 1 = p by ring]
    exact Submodule.sub_mem _ h2 h3)⟩

/-- `1 - φ ψ = D k + k D` -/
theorem phi_psi (x : GM (JI i) (Sm i)) : x - closedHom (phi i hl) (closedHom (psi i) x) = (GM (JI i) (Sm i)).differential ((kC i hl).1 x) + (kC i hl).1 ((GM (JI i) (Sm i)).differential x) := by
  have h2 := kap_d i (IU_le i (sI i x).2)
  have h3 : dG Q (tl i * kap i (x.1 : Im i × Pm i).2.1) = _ := d_tl_mul i _
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · show (x.1 : Im i × Pm i).1.1 - ((closedHom (phi i hl) (closedHom (psi i) x) : UJ (JI i) (Sm i)).1 : Im i × Pm i).1.1 = ((Sm i).differential (((rho i (sI i x), 0) : Im i × Pm i) : Sm i) : Im i × Pm i).1.1 + (rho i (sI i ((GM (JI i) (Sm i)).differential x))).1
    rw [phi_apply, psi_apply, tau_tau, phiL_1, Sd_1]
    show (x.1 : Im i × Pm i).1.1 - (tl i * kap i (x.1 : Im i × Pm i).1.1 - dG Q (tl i) * kap i (x.1 : Im i × Pm i).2.1) =
      -dG Q ((x.1 : Im i × Pm i).2.1 - tl i * kap i (x.1 : Im i × Pm i).2.1) + (((Sm i).differential x.1 : Im i × Pm i).2.1 - tl i * kap i ((Sm i).differential x.1 : Im i × Pm i).2.1)
    rw [Sd_2, map_sub, h3, map_add, show kap i (dG Q (x.1 : Im i × Pm i).2.1) = _ from h2, mul_add, mul_smul_comm]
    show _ - (_ - _ * _) = -(_ - (_ + zN • (tl i * dG Q (kap i (x.1 : Im i × Pm i).2.1)))) + (_ - (_ + zN • (tl i * dG Q (kap i (x.1 : Im i × Pm i).2.1))))
    abel
  · show (x.1 : Im i × Pm i).2.1 - ((closedHom (phi i hl) (closedHom (psi i) x) : UJ (JI i) (Sm i)).1 : Im i × Pm i).2.1 = ((Sm i).differential (((rho i (sI i x), 0) : Im i × Pm i) : Sm i) : Im i × Pm i).2.1 + 0
    rw [phi_apply, psi_apply, tau_tau, phiL_2, Sd_2]
    show (x.1 : Im i × Pm i).2.1 - tl i * kap i (x.1 : Im i × Pm i).2.1 = (x.1 : Im i × Pm i).2.1 - tl i * kap i (x.1 : Im i × Pm i).2.1 + dG Q 0 + 0
    rw [map_zero, add_zero, add_zero]

/-- **`G S_i ≅ S_i[N-1]`**, with the two maps -/
theorem gs_maps : ∃ e : Hof (GM (JI i) (Sm i)) ≅ Hof ((Sm i).shift (NN - 1)), e.hom = Hm (psi i) ∧ e.inv = Hm (phi i hl) :=
  iso_mk (psi i) (phi i hl) ⟨kC i hl, phi_psi i hl⟩ ⟨0, fun y => by
    rw [psi_phi i hl y, sub_self]
    show 0 = ((Sm i).shift (NN - 1)).differential 0 + 0
    rw [map_zero, add_zero]⟩

end Main

end Quiver

end SIMPLESN.TW.GP

end

section

namespace SIMPLESN.TW.GP

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TauCeti.PathAlgebra TWIST DN GSI

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

def GS (i : Q) : Prop := IsEmpty (i ⟶ i) → Nonempty ((GI i).obj (Hof (Sm i)) ≅ (Hof (Sm i))⟦NN - 1⟧)

/-- **8 (a) for each simple object `S` of `D` at `i`**: `G S` is in `D`, `G S ≅ S[N-1]`, and `S` is in the image of `G` on `D` -/
def GSD (i : Q) : Prop := IsEmpty (i ⟶ i) → ∀ S : DQ Q, IsSimpleAt i S →
  (FinCoh (gam Q) ⊓ KProj (gam Q)) ((GI i).obj S.obj) ∧ Nonempty ((GI i).obj S.obj ≅ S.obj⟦NN - 1⟧) ∧ ∃ E' : DQ Q, Nonempty ((GI i).obj E'.obj ≅ S.obj)

/-- **`G S_i ≅ S_i[N-1]`** -/
theorem gs (i : Q) : GS i := fun hl => ⟨(gs_maps i hl).choose⟩

/-- `G (S_i[1-N]) ≅ S_i` -/
theorem gs_neg (i : Q) (hl : IsEmpty (i ⟶ i)) : Nonempty ((GI i).obj (Hof ((Sm i).shift (1 - NN))) ≅ Hof (Sm i)) := by
  obtain ⟨e⟩ := GM_shift (h := gam Q) (JI i) (Sm i) (1 - NN)
  obtain ⟨e'⟩ := gs i hl
  exact ⟨e.trans (((shiftFunctor (Ho (gam Q)) (1 - NN)).mapIso e').trans ((shiftFunctorCompIsoId (Ho (gam Q)) (NN - 1) (1 - NN) (by ring)).app (Hof (Sm i))))⟩

theorem gsd (i : Q) : GSD i := fun hl S hS => by
  obtain ⟨s⟩ := simple_unique hl hS (isSimpleAt_So i)
  have s' : S.obj ≅ Hof (Sm i) := (ObjectProperty.ι _).mapIso s
  obtain ⟨e⟩ := gs i hl
  have e2 : (GI i).obj S.obj ≅ S.obj⟦NN - 1⟧ := ((GI i).mapIso s').trans (e.trans ((shiftFunctor (Ho (gam Q)) (NN - 1)).mapIso s'.symm))
  obtain ⟨e'⟩ := gs_neg i hl
  exact ⟨(FinCoh (gam Q) ⊓ KProj (gam Q)).prop_of_iso e2.symm ((FinCoh (gam Q) ⊓ KProj (gam Q)).le_shift (NN - 1) _ S.property), ⟨e2⟩, (So Q i)⟦1 - NN⟧, ⟨((GI i).mapIso (((FinCoh (gam Q) ⊓ KProj (gam Q)).ι.commShiftIso (1 - NN)).app (So Q i))).trans (e'.trans s'.symm)⟩⟩

end Quiver

end SIMPLESN.TW.GP

end

section

namespace SIMPLESN.K7

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab TWISTN

open KTWIST hiding Sph3 Perf hd_self hd_self0 perf_dim cohd sph_ne isIso_of_ne step2 step3 step3' step4 step5 k7

universe v u

section K7

variable [SIMPLESN.Dim]

local notation "NN" => SIMPLESN.NN

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem hd_self {S : C} (hS : Sph NN S) (n m : ℤ) : hd S (S⟦n⟧) m = if n = m ∨ n = m + NN then 1 else 0 := by
  have := LinearEquiv.finrank_eq (shE'' S S (n - m) m n (by omega))
  rw [hd, ← this, hS (n - m)]
  exact if_congr (by omega) rfl rfl

theorem hd_self0 {S : C} (hS : Sph NN S) (m : ℤ) : hd S S m = if m = 0 ∨ m = -NN then 1 else 0 := by
  have := hd_iso S (E := S⟦(0 : ℤ)⟧) (F := S) ((shiftFunctorZero C ℤ).app S) m
  rw [← this, hd_self hS]
  exact if_congr (by omega) rfl rfl

/-- a perfect pairing gives equal dimensions -/
theorem perf_dim {S E : C} (h1 : Module.finrank ℂ (S ⟶ S⟦NN⟧) = 1) (hP : Perf NN S) [Module.Finite ℂ (S ⟶ E)] :
    Module.Finite ℂ (E ⟶ S⟦NN⟧) ∧ Module.finrank ℂ (E ⟶ S⟦NN⟧) = Module.finrank ℂ (S ⟶ E) := by
  have : Module.Finite ℂ (S ⟶ S⟦NN⟧) := Module.finite_of_finrank_eq_succ h1
  let φ : (S ⟶ S⟦NN⟧) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_self])
  let L : (S ⟶ E) →ₗ[ℂ] Module.Dual ℂ (E ⟶ S⟦NN⟧) := (Linear.comp S E (S⟦NN⟧)).compr₂ φ.toLinearMap
  have hL : ∀ f g, L f g = φ (f ≫ g) := fun f g => rfl
  have i1 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f hf => by
    by_contra h
    obtain ⟨g, hg⟩ := (hP E).1 f h
    exact hg (φ.injective (by rw [← hL, hf, map_zero]; rfl))
  have i2 : Function.Injective L.flip := (injective_iff_map_eq_zero L.flip).2 fun g hg => by
    by_contra h
    obtain ⟨f, hf⟩ := (hP E).2 g h
    exact hf (φ.injective (by rw [← hL, ← L.flip_apply, hg, map_zero]; rfl))
  have f1 : Module.Finite ℂ (E ⟶ S⟦NN⟧) := Module.Finite.of_injective L.flip i2
  refine ⟨f1, le_antisymm ?_ ?_⟩
  · simpa using LinearMap.finrank_le_finrank_of_injective i2
  · simpa using LinearMap.finrank_le_finrank_of_injective i1

theorem cohd {S E : C} (hS : Sph NN S) (hP : Perf NN S) (n : ℤ) [Module.Finite ℂ (S⟦n - NN⟧ ⟶ E)] : Module.Finite ℂ (E ⟶ S⟦n⟧) ∧ Module.finrank ℂ (E ⟶ S⟦n⟧) = hd S E (n - NN) := by
  let e1 := shE' S E (n - NN) (NN - n) 0 (by omega)
  let e1' := e1.trans (Linear.homCongr ℂ ((shiftFunctorZero C ℤ).app S) (Iso.refl _))
  have : Module.Finite ℂ (S ⟶ E⟦NN - n⟧) := Module.Finite.equiv e1'
  obtain ⟨h1, h2⟩ := perf_dim (E := E⟦NN - n⟧) (by simpa using hS NN) hP
  let e2 := shE'' E S n (NN - n) NN (by omega)
  exact ⟨Module.Finite.equiv e2.symm, by rw [e2.finrank_eq, h2]; exact e1'.finrank_eq.symm⟩

variable {S E F : C} {η : E ⟶ F}

theorem Dt_hdX (D : Dt S E F η) (hS : Sph NN S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (m : ℤ) : hd S D.X m = hd S E m + hd S E (m + NN) := by
  have hN := SIMPLESN.hNN
  rw [hd, (D.eqv _).finrank_eq, Module.finrank_pi_fintype, ← D.cnt, ← D.cnt, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := hd_self hS (D.r p) m
  rw [hd] at this
  rw [this]
  split_ifs <;> omega

/-- STEP 1: `Hom(S[m], ΦE) = Hom(S[m+N-1], E)`. -/
theorem Dt_hd_eq (D : Dt S E F η) (hS : Sph NN S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (m : ℤ) : hd S F m = hd S E (m + (NN - 1)) := by
  have hN := SIMPLESN.hNN
  have honto : ∀ f : S⟦m⟧ ⟶ E⟦(1 : ℤ)⟧, ∃ g : S⟦m⟧ ⟶ D.X⟦(1 : ℤ)⟧, g ≫ D.ev⟦(1 : ℤ)⟧' = f := fun f => by
    obtain ⟨f', rfl⟩ := (shE' S E (m - 1) 1 m (by omega)).surjective f
    obtain ⟨g, rfl⟩ := D.onto _ f'
    exact ⟨shE' S D.X (m - 1) 1 m (by omega) g, shE'_comp _ _ _ _ _ _⟩
  let a : (S⟦m⟧ ⟶ F) →ₗ[ℂ] (S⟦m⟧ ⟶ D.X⟦(1 : ℤ)⟧) := Linear.rightComp ℂ _ D.δ
  let b : (S⟦m⟧ ⟶ D.X⟦(1 : ℤ)⟧) →ₗ[ℂ] (S⟦m⟧ ⟶ E⟦(1 : ℤ)⟧) := Linear.rightComp ℂ _ (D.ev⟦(1 : ℤ)⟧')
  have hb : Function.Surjective b := honto
  have ha : Function.Injective a := (injective_iff_map_eq_zero a).2 fun f hf => by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ D.tri f hf
    obtain ⟨g', hg'⟩ := D.onto _ g
    have e : D.ev ≫ η = 0 := comp_distTriang_mor_zero₁₂ _ D.tri
    rw [hg, ← hg']
    change (g' ≫ D.ev) ≫ η = 0
    rw [Category.assoc, e, comp_zero]
  have hab : LinearMap.range a = LinearMap.ker b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have e : D.δ ≫ D.ev⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ D.tri
      change (y ≫ D.δ) ≫ D.ev⟦(1 : ℤ)⟧' = 0
      rw [Category.assoc, e, comp_zero]
    · intro hx
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ D.tri x hx
      exact ⟨y, hy.symm⟩
  have f1 := hF F m
  have f2 := hF (D.X⟦(1 : ℤ)⟧) m
  have f3 := hF (E⟦(1 : ℤ)⟧) m
  have e1 := LinearMap.finrank_range_add_finrank_ker b
  rw [LinearMap.range_eq_top.2 hb, finrank_top, ← hab, LinearMap.finrank_range_of_inj ha] at e1
  have e2 : hd S (E⟦(1 : ℤ)⟧) m + hd S F m = hd S (D.X⟦(1 : ℤ)⟧) m := e1
  rw [hd_shift, hd_shift, Dt_hdX D hS hF, show m - 1 + NN = m + (NN - 1) by omega] at e2
  omega

end K7

section Steps

variable [SIMPLESN.Dim]

local notation "NN" => SIMPLESN.NN

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem sph_ne {S : C} (hS : Sph NN S) : ¬ IsZero S := fun h => by
  have h0 := hd_self0 hS 0
  have : Subsingleton (S⟦(0 : ℤ)⟧ ⟶ S) := ⟨fun a b => h.eq_of_tgt a b⟩
  rw [hd, Module.finrank_zero_of_subsingleton] at h0
  simp at h0

/-- each non-zero map `S[0] → S` is an isomorphism -/
theorem isIso_of_ne {S : C} (hS : Sph NN S) (f : S⟦(0 : ℤ)⟧ ⟶ S) (hf : f ≠ 0) : IsIso f := by
  have h0 : hd S S 0 = 1 := by rw [hd_self0 hS]; simp
  let e : S⟦(0 : ℤ)⟧ ≅ S := (shiftFunctorZero C ℤ).app S
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).1 h0 e.hom
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    refine sph_ne hS ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e.inv_hom_id, ← hc, comp_zero]
  have hf' : f = c⁻¹ • e.hom := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c • e.inv, ?_, ?_⟩
  · rw [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, e.hom_inv_id]
  · rw [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, e.inv_hom_id]

/-- `Φ S = S[1-N]` -/
theorem Dt_at_self {S F : C} {η : S ⟶ F} (D : Dt S S F η) (hS : Sph NN S) : Nonempty (F ≅ S⟦1 - NN⟧) := by
  have hN := SIMPLESN.hNN
  have c0 := D.cnt 0
  have c1 := D.cnt (-NN)
  rw [hd_self0 hS] at c0 c1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (c0.trans (by simp))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (c1.trans (by simp))
  have hp0 : D.r p = 0 := by
    have : p ∈ Finset.univ.filter fun p => D.r p = 0 := by rw [hp]; simp
    simpa using this
  have hq0 : D.r q = -NN := by
    have : q ∈ Finset.univ.filter fun p => D.r p = -NN := by rw [hq]; simp
    simpa using this
  have hpq : p ≠ q := by rintro rfl; omega
  have hall : ∀ t, t ≠ p → t = q := fun t ht => by
    have h1 : hd S S (D.r t) ≠ 0 := fun h => D.ne t (by have := D.fin (D.r t); exact zero_of_hd h _)
    rw [hd_self0 hS] at h1
    have h2 : D.r t = 0 ∨ D.r t = -NN := by by_contra h; simp [h] at h1
    rcases h2 with h2 | h2
    · exact absurd (by have : t ∈ Finset.univ.filter fun p => D.r p = 0 := by simp [h2]
                       rw [hp] at this; simpa using this) ht
    · have : t ∈ Finset.univ.filter fun p => D.r p = -NN := by simp [h2]
      rw [hq] at this; simpa using this
  have hsum : D.π p ≫ D.ι p + D.π q ≫ D.ι q = 𝟙 D.X := by
    rw [← D.hs, ← Finset.sum_pair (f := fun p => D.π p ≫ D.ι p) hpq]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact absurd (hall t ht.1) ht.2
  have hiso : ∀ (n : ℤ), n = 0 → ∀ f : S⟦n⟧ ⟶ S, f ≠ 0 → IsIso f := by rintro _ rfl f hf; exact isIso_of_ne hS f hf
  have i1 : IsIso (D.ι p ≫ D.ev) := hiso _ hp0 _ (D.ne p)
  let s : S ⟶ D.X := inv (D.ι p ≫ D.ev) ≫ D.ι p
  have s1 : s ≫ D.ev = 𝟙 _ := by simp [s]
  have s2 : D.ι p ≫ D.ev ≫ s = D.ι p := by simp only [s]; rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  have s3 : s ≫ D.π q = 0 := by simp only [s, Category.assoc, D.h2 _ _ hpq, comp_zero]
  let w : S⟦D.r q⟧ ⟶ D.X := D.ι q - (D.ι q ≫ D.ev) ≫ s
  have w1 : w ≫ D.ev = 0 := by simp only [w, Preadditive.sub_comp, Category.assoc, s1, Category.comp_id, sub_self]
  have w2 : w ≫ D.π q = 𝟙 _ := by simp only [w, Preadditive.sub_comp, Category.assoc, s3, comp_zero, sub_zero, D.h1]
  have w3 : D.π q ≫ w = 𝟙 _ - D.ev ≫ s := by
    have : D.ev ≫ s = D.π p ≫ D.ι p + D.π q ≫ (D.ι q ≫ D.ev) ≫ s := by
      conv_lhs => rw [← Category.id_comp D.ev, ← hsum]
      simp only [Preadditive.add_comp, Category.assoc, s2]
    rw [this, ← hsum]
    simp only [w, Preadditive.comp_sub]
    abel
  have hη : η = 0 := by
    have e : D.ev ≫ η = 0 := comp_distTriang_mor_zero₁₂ _ D.tri
    rw [← Category.id_comp η, ← s1, Category.assoc, e, comp_zero]
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ D.tri (w⟦(1 : ℤ)⟧') (by
    change w⟦(1 : ℤ)⟧' ≫ D.ev⟦(1 : ℤ)⟧' = 0
    rw [← Functor.map_comp, w1, Functor.map_zero])
  change S⟦D.r q⟧⟦(1 : ℤ)⟧ ⟶ F at t
  have ht : w⟦(1 : ℤ)⟧' = t ≫ D.δ := ht
  have e1 : D.δ ≫ D.ev⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ D.tri
  let i : F ≅ S⟦D.r q⟧⟦(1 : ℤ)⟧ := {
    hom := D.δ ≫ (D.π q)⟦(1 : ℤ)⟧'
    inv := t
    inv_hom_id := by rw [← Category.assoc, ← ht, ← Functor.map_comp, w2]; exact (shiftFunctor C (1 : ℤ)).map_id _
    hom_inv_id := by
      have e2 : ((D.δ ≫ (D.π q)⟦(1 : ℤ)⟧') ≫ t - 𝟙 F) ≫ D.δ = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, ← ht, Category.assoc, ← Functor.map_comp, w3, Functor.map_sub, Functor.map_comp, Preadditive.comp_sub, ← Category.assoc D.δ, e1]
        simp
      obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₃ _ D.tri _ e2
      have hz : (D.δ ≫ (D.π q)⟦(1 : ℤ)⟧') ≫ t - 𝟙 F = z ≫ η := hz
      exact sub_eq_zero.1 (hz.trans ((congrArg (z ≫ ·) hη).trans comp_zero)) }
  exact ⟨i ≪≫ ((shiftFunctorAdd' C (D.r q) 1 (1 - NN) (by omega)).app S).symm⟩

variable {S : C} {Φ : C ⥤ C} {η : 𝟭 C ⟶ Φ}

/-- STEP 2: `Φ g ≠ 0` for `g ≠ 0` in `Hom(S, S[N])`. -/
theorem step2 (hS : Sph NN S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) [Φ.CommShift ℤ] [Φ.IsTriangulated] (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + (NN - 1)))
    (g : S ⟶ S⟦NN⟧) (hg : g ≠ 0) : Φ.map g ≠ 0 := fun hΦ => by
  have hN := SIMPLESN.hNN
  obtain ⟨K, a, b, hT⟩ := distinguished_cocone_triangle g
  have hK : hd S K 0 = 0 := by
    have : Subsingleton (S⟦(0 : ℤ)⟧ ⟶ K) := ⟨fun x y => by
      have : ∀ x : S ⟶ K, x = 0 := fun x => by
        have h1 : x ≫ b = 0 := by
          have := hS 1
          have hfin : Module.Finite ℂ (S ⟶ S⟦(1 : ℤ)⟧) := Module.Finite.equiv (Linear.homCongr ℂ ((shiftFunctorZero C ℤ).app S) (Iso.refl (S⟦(1 : ℤ)⟧)))
          have : Subsingleton (S ⟶ S⟦(1 : ℤ)⟧) := Module.finrank_zero_iff.1 (by rw [this, ite_eq_right (by omega)])
          exact Subsingleton.elim _ _
        obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT x h1
        have hy : x = y ≫ a := hy
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' g hg).1 (by simpa using hS NN) y
        have e : g ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
        rw [hy, ← hc, Linear.smul_comp, e, smul_zero]
      let e : S⟦(0 : ℤ)⟧ ≅ S := (shiftFunctorZero C ℤ).app S
      rw [← cancel_epi e.inv, this (e.inv ≫ x), this (e.inv ≫ y)]⟩
    exact Module.finrank_zero_of_subsingleton
  have h2 : hd S (Φ.obj K) (1 - NN) = 0 := by rw [hd2, show (1 - NN + (NN - 1) : ℤ) = 0 by ring]; exact hK
  have h3 : hd S (Φ.obj (S⟦NN⟧)) (1 - NN) = 1 := by rw [hd2, hd_self hS, ite_eq_left (Or.inr (by ring))]
  have : Nontrivial (S⟦1 - NN⟧ ⟶ Φ.obj (S⟦NN⟧)) := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [← hd, h3]; exact one_pos)
  obtain ⟨z, hz⟩ := exists_ne (0 : S⟦1 - NN⟧ ⟶ Φ.obj (S⟦NN⟧))
  have hfin := hF (Φ.obj K) (1 - NN)
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (Φ.map_distinguished _ hT) z (zero_of_hd h2 _)
  have hy : z = y ≫ Φ.map g := hy
  exact hz (by rw [hy, hΦ, comp_zero])

/-- STEP 3 for `S[N]`: `Φ` is bijective on the maps from `E` to `S[N]`. -/
theorem step3 (hS : Sph NN S) (hP : Perf NN S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + (NN - 1))) (hself : Nonempty (Φ.obj S ≅ S⟦1 - NN⟧)) (E : C) : Bj Φ E (S⟦NN⟧) := by
  have hN := SIMPLESN.hNN
  obtain ⟨i⟩ := hself
  have i1 := hF E (NN - NN)
  have i2 := hF (Φ.obj E) (1 - NN)
  obtain ⟨a1, a2⟩ := cohd (E := E) hS hP NN
  obtain ⟨b1, b2⟩ := cohd (E := Φ.obj E) hS hP 1
  let j : S⟦(1 : ℤ)⟧ ≅ Φ.obj (S⟦NN⟧) := (shiftFunctorAdd' C (1 - NN) NN 1 (by omega)).app S ≪≫ (shiftFunctor C NN).mapIso i.symm ≪≫ ((Φ.commShiftIso NN).app S).symm
  let e := Linear.homCongr ℂ (Iso.refl (Φ.obj E)) j
  have c1 : Module.Finite ℂ (Φ.obj E ⟶ Φ.obj (S⟦NN⟧)) := Module.Finite.equiv e
  let N : (E ⟶ S⟦NN⟧) →ₗ[ℂ] (Φ.obj E ⟶ Φ.obj (S⟦NN⟧)) := Φ.mapLinearMap ℂ
  have hN : Function.Injective N := (injective_iff_map_eq_zero N).2 fun f hf => by
    by_contra h
    obtain ⟨g, hg⟩ := (hP E).2 f h
    refine step2 hS hF hd2 _ hg ?_
    have hf : Φ.map f = 0 := hf
    rw [Φ.map_comp, hf, comp_zero]
  refine ⟨hN, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hN⟩
  rw [← e.finrank_eq, a2, b2, hd2]
  congr 1; ring

/-- STEP 3 for all shifts of `S`. -/
theorem step3' [Φ.CommShift ℤ] (h : ∀ E, Bj Φ E (S⟦NN⟧)) (n : ℤ) (E : C) : Bj Φ E (S⟦n⟧) :=
  bj_shift (NN - n) (bj_iso (Iso.refl _) ((shiftFunctorAdd' C n (NN - n) NN (by omega)).app S) (h _))

/-- STEP 4: `Φ` is bijective on the maps from `E` to `G`, if `Hom(S[*], E)` and `Hom(S[*], G)` are far from each other. -/
theorem step4 (hS : Sph NN S) (hP : Perf NN S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (hD : ∀ E, Nonempty (Dt S E (Φ.obj E) (η.app E))) (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + (NN - 1)))
    (E G : C) (h : ∀ n, hd S E n ≠ 0 → hd S G (n + (NN - 1)) = 0 ∧ hd S G (n + NN) = 0) : Bj Φ E G := by
  have hN := SIMPLESN.hNN
  obtain ⟨DE⟩ := hD E
  obtain ⟨DG⟩ := hD G
  have hco : ∀ (E : C) (n : ℤ), hd S E (n - NN) = 0 → ∀ f : E ⟶ S⟦n⟧, f = 0 := fun E n h f => by
    have := hF E (n - NN)
    obtain ⟨a1, a2⟩ := cohd (E := E) hS hP n
    have : Subsingleton (E ⟶ S⟦n⟧) := Module.finrank_zero_iff.1 (a2.trans h)
    exact Subsingleton.elim _ _
  have z1 : ∀ f : E ⟶ DG.X, f = 0 := zero_in DG fun n hn => hco _ _ (by
    by_contra h'; exact hn (by have := (h _ h').2; rwa [show n - NN + NN = n by omega] at this))
  have z2 : ∀ f : E ⟶ DG.X⟦(1 : ℤ)⟧, f = 0 := zero_shift' (zero_in DG fun n hn => hco _ _ (by
    rw [hd_shift]
    by_contra h'; exact hn (by have := (h _ h').1; rwa [show n - NN - -1 + (NN - 1) = n by omega] at this)))
  have z3 : ∀ f : DE.X ⟶ Φ.obj G, f = 0 := zero_out DE fun n hn f => by
    have := hF (Φ.obj G) n
    exact zero_of_hd (by rw [hd2]; exact (h n hn).1) f
  have z4 : ∀ f : DE.X⟦(1 : ℤ)⟧ ⟶ Φ.obj G, f = 0 := zero_shift (zero_out DE fun n hn f => by
    have := hF ((Φ.obj G)⟦(-1 : ℤ)⟧) n
    exact zero_of_hd (by rw [hd_shift, hd2]; have := (h n hn).2; rwa [show n - -1 + (NN - 1) = n + NN by omega]) f)
  have nat : ∀ f : E ⟶ G, f ≫ η.app G = η.app E ≫ Φ.map f := fun f => η.naturality f
  have inj : ∀ y : Φ.obj E ⟶ Φ.obj G, η.app E ≫ y = 0 → y = 0 := fun y hy => by
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ DE.tri y hy
    have hg : y = DE.δ ≫ g := hg
    rw [hg, z4 g, comp_zero]
  constructor
  · intro f g hfg
    have hfg : Φ.map f = Φ.map g := hfg
    have e : (f - g) ≫ η.app G = 0 := by rw [Preadditive.sub_comp, nat, nat, hfg, sub_self]
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ DG.tri (f - g) e
    have hx : f - g = x ≫ DG.ev := hx
    rw [z1 x, zero_comp] at hx
    exact sub_eq_zero.1 hx
  · intro y
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ DG.tri (η.app E ≫ y) (z2 _)
    have hf : η.app E ≫ y = f ≫ η.app G := hf
    refine ⟨f, ?_⟩
    change Φ.map f = y
    exact sub_eq_zero.1 (inj _ (by rw [Preadditive.comp_sub, ← nat, ← hf, sub_self]))

/-- STEP 5: `Φ` is fully faithful. -/
theorem step5 (hS : Sph NN S) (hP : Perf NN S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (hD : ∀ E, Nonempty (Dt S E (Φ.obj E) (η.app E))) (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + (NN - 1)))
    [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated] (E G : C) : Bj Φ E G := by
  have hN := SIMPLESN.hNN
  have hself : Nonempty (Φ.obj S ≅ S⟦1 - NN⟧) := (hD S).elim fun D => Dt_at_self D hS
  have h3 := fun (n : ℤ) E => step3' (step3 hS hP hF hd2 hself) n E
  have hit : ∀ (k : ℕ) (m : ℤ), hd S (itr Φ G k) m = hd S G (m + (NN - 1) * k) := fun k => by
    induction k with
    | zero => intro m; simp [itr]
    | succ k ih => intro m; rw [itr, hd2, ih]; congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (hD E).elim bounded
  obtain ⟨B, hB⟩ := (hD G).elim bounded
  have far : ∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G (A + B)) := fun j => step4 hS hP hF hD hd2 _ _ fun n hn => by
    rw [hd_shift] at hn
    have h1 := abs_le.1 (hA _ hn)
    have hm : (2 : ℤ) * ((A + B : ℕ) : ℤ) ≤ (NN - 1) * ((A + B : ℕ) : ℤ) := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    constructor
    · rw [hit]; by_contra h; have := abs_le.1 (hB _ h); omega
    · rw [hit]; by_contra h; have := abs_le.1 (hB _ h); omega
  have down : ∀ k : ℕ, (∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G (k + 1))) → ∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G k) := fun k hk j => by
    obtain ⟨D⟩ := hD (itr Φ G k)
    have h1 := step3X h3 D (E⟦(j : ℤ)⟧)
    refine bj_tri _ D.tri h1.1 h1.2 (hk j) (bj_shift 1 (bj_iso ((shiftFunctorAdd' C (j : ℤ) 1 ((j + 1 : ℕ) : ℤ) (by push_cast; rfl)).app E) ?_ (hk (j + 1))))
    exact ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app (itr Φ G (k + 1))).symm
  have all : ∀ k : ℕ, k ≤ A + B → ∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G (A + B - k)) := fun k => by
    induction k with
    | zero => intro _; exact far
    | succ k ih =>
      intro hk
      refine down _ ?_
      rw [show A + B - (k + 1) + 1 = A + B - k by omega]
      exact ih (by omega)
  have := all (A + B) le_rfl 0
  rw [Nat.sub_self] at this
  exact bj_iso ((shiftFunctorZero C ℤ).app E) (Iso.refl _) this

end Steps

/-- **K7 for `N`**: `Φ` is an equivalence. `k7N` below gives the text of `UNIT_K7N`. -/
theorem k7 [SIMPLESN.Dim] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
    [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {S : C} (hS : Sph SIMPLESN.NN S) (hP : Perf SIMPLESN.NN S) (Φ : C ⥤ C) [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated] (hT : TwTri S Φ) : Φ.IsEquivalence := by
  have hN := SIMPLESN.hNN
  obtain ⟨η, hη⟩ := hT
  have hD : ∀ E, Nonempty (Dt S E (Φ.obj E) (η.app E)) := fun E => exists_dt (hη E)
  have hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E) := fun E => (hD E).elim fun D => D.fin
  have hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + (SIMPLESN.NN - 1)) := fun E m => (hD E).elim fun D => Dt_hd_eq D hS hF m
  have hB := step5 hS hP hF hD hd2
  have full : Φ.Full := ⟨fun {E G} => (hB E G).2⟩
  have faith : Φ.Faithful := ⟨fun {E G} _ _ h => (hB E G).1 h⟩
  refine { essSurj := ⟨fun E => ?_⟩ }
  obtain ⟨i⟩ : Nonempty (Φ.obj S ≅ S⟦1 - SIMPLESN.NN⟧) := (hD S).elim fun D => Dt_at_self D hS
  obtain ⟨D⟩ := hD E
  have hs : ∀ n : ℤ, Φ.obj (S⟦n + (SIMPLESN.NN - 1)⟧) ≅ S⟦n⟧ := fun n => (Φ.commShiftIso (n + (SIMPLESN.NN - 1))).app S ≪≫ (shiftFunctor C (n + (SIMPLESN.NN - 1))).mapIso i ≪≫ ((shiftFunctorAdd' C (1 - SIMPLESN.NN) (n + (SIMPLESN.NN - 1)) n (by omega)).app S).symm
  have hX : Φ.essImage D.X := by
    let b := fun p => S⟦D.r p + (SIMPLESN.NN - 1)⟧
    exact ⟨⨁ b, ⟨Φ.mapBiproduct b ≪≫ biproduct.mapIso (fun p => hs (D.r p)) ≪≫ (biproduct.isColimit _).coconePointUniqueUpToIso D.colim⟩⟩
  exact Φ.essImage.ext_of_isTriangulatedClosed₂ _ D.tri hX ⟨E, ⟨Iso.refl _⟩⟩

end SIMPLESN.K7

end

section

namespace SIMPLESN.TW.KA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra TWIST DN K8A

section Quiver

variable [Dim] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 1 holds: the instances of `GF` -/
theorem tri (i : Q) : TW.TRI i := ⟨inferInstance, inferInstance⟩

theorem qinv_of (i : Q) (hl : IsEmpty (i ⟶ i)) (hS : STAB Q) (hF : FFD i) (hE : ESS Q) : ∃ Φ : DQ Q ⥤ DQ Q, IsQInv i Φ := by
  have hs : StabAt i := hS i hl
  have := GD_equiv i hs hF (hE i hl hF)
  obtain ⟨Φ, h1, h2, h3, ⟨e⟩⟩ := K8A.absInv (GD i hs)
  exact ⟨Φ, h1, h2, h3, ⟨(Functor.isoWhiskerRight e (inD Q) : (Φ ⋙ GD i hs) ⋙ inD Q ≅ 𝟭 _ ⋙ inD Q)⟩⟩

variable (Q) in
def ISTWSO : Prop := ∀ i : Q, IsEmpty (i ⟶ i) → BASIS Q → FFPD i → FAM Q → ∀ Φ : DQ Q ⥤ DQ Q, IsQInv i Φ → IsTwist (So Q i) Φ

theorem sims (i : Q) (hl : IsEmpty (i ⟶ i)) : TG.SIM i := (GP.gsd i hl (So Q i) (isSimpleAt_So i)).2.2

theorem input (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) : INPUT Q :=
  have g : GENS Q := TG.gens hQ
  have s : STAB Q := ST.stab g TG.cells tri
  ⟨fun i _ => tri i, unitProof_BASIS Q, keys, g, s, TG.ess hQ tri s sims, fun i hi => ffd keys TG.cells g i hi⟩

/-- a spherical twist in `S_i` at each node without a loop, from the inputs and step 9 (b) -/
theorem twist_of (hT : ISTWSO Q) (h : INPUT Q) (i : Q) (hl : IsEmpty (i ⟶ i)) : ∃ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ := by
  obtain ⟨-, h9, hK, hG, h6, h8, h7⟩ := h
  obtain ⟨Φ, hΦ⟩ := qinv_of i hl h6 (h7 i hl) h8
  exact ⟨Φ, hT i hl h9 (fun F => ffp_all hK hG i hl i F) fam_of Φ hΦ⟩

/-- **the spherical twist in `S_i`** -/
theorem tw_So (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) : ∃ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ :=
  twist_of (fun i hl hB hP hF Φ hΦ => isTwist_So i hl hB hP hF Φ hΦ) (input hQ) i (TWIST10.no_loop hQ i)

end Quiver

end SIMPLESN.TW.KA

end

section

namespace TWISTN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (Dt hd shE' hd_shift exists_dt)

universe v u

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- an additive function on a finite direct sum -/
theorem addv_bi {G : Type*} [AddCommGroup G] {f : C → G} (hf : Addv f) (J : Type) [Fintype J] : ∀ Y : J → C, f (⨁ Y) = ∑ p, f (Y p) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ Y : J → C, f (⨁ Y) = ∑ p, f (Y p)) ?_ ?_ ?_ J
  · intro α β _ e h Y
    let _ := Fintype.ofEquiv β e.symm
    rw [← hf.iso (biproduct.reindex e Y), h (Y ∘ e)]
    exact Equiv.sum_comp e fun p => f (Y p)
  · intro Y
    rw [hf.zero ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => j.elim))]
    simp
  · intro α _ h Y
    let e : ⨁ Y ≅ Y none ⊞ ⨁ fun j => Y (some j) :=
      { hom := biprod.lift (biproduct.π Y none) (biproduct.lift fun j => biproduct.π Y (some j))
        inv := biprod.desc (biproduct.ι Y none) (biproduct.desc fun j => biproduct.ι Y (some j))
        hom_inv_id := by
          rw [biprod.lift_desc, biproduct.lift_desc, ← biproduct.total (f := Y), Fintype.sum_option]
        inv_hom_id := by
          refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biproduct.hom_ext' _ _ fun j => biprod.hom_ext _ _ ?_ (biproduct.hom_ext _ _ fun k => ?_))
          · simp
          · refine biproduct.hom_ext _ _ fun k => ?_
            simp
          · simp
          · by_cases hjk : j = k
            · subst hjk; simp
            · simp [biproduct.ι_π_ne _ hjk, biproduct.ι_π_ne Y fun h => hjk (Option.some.inj h)] }
    have h1 : f (Y none ⊞ ⨁ fun j => Y (some j)) = f (Y none) + f (⨁ fun j => Y (some j)) := hf _ (binaryBiproductTriangle_distinguished _ _)
    rw [hf.iso e, h1, h, Fintype.sum_option]

/-- an additive function on a shift -/
theorem addv_shift {G : Type*} [AddCommGroup G] {f : C → G} (hf : Addv f) (X : C) (n : ℤ) : f (X⟦n⟧) = (n.negOnePow : ℤ) • f X := by
  have st : ∀ n : ℤ, f (X⟦n + 1⟧) = -f (X⟦n⟧) := fun n => (hf.iso ((shiftFunctorAdd' C n 1 (n + 1) rfl).app X)).trans (hf.sh _)
  induction n using Int.induction_on with
  | zero => rw [hf.iso ((shiftFunctorZero C ℤ).app X)]; simp
  | succ i ih => rw [st, ih, Int.negOnePow_succ]; simp
  | pred i ih =>
    have h := st (-i - 1)
    rw [sub_add_cancel, ih] at h
    rw [Int.negOnePow_sub, Int.negOnePow_one, ← neg_eq_iff_eq_neg.2 h]; simp

variable [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- `Σ_p (-1)^(r p) = χ(S, E)` for the direct sum `X = ⊕ Hom(S[n], E) ⊗ S[n]` -/
theorem Dt_chi {S E F : C} {η : E ⟶ F} (D : Dt S E F η) : ∑ p, ((D.r p).negOnePow : ℤ) = DICT.chi S E := by
  classical
  have h1 : ∀ m : ℤ, Module.finrank ℂ (S ⟶ E⟦m⟧) = hd S E (-m) := fun m => by
    have := hd_shift S E m 0
    rw [zero_sub] at this
    rw [← this]
    exact LinearEquiv.finrank_eq (Linear.homCongr ℂ ((shiftFunctorZero C ℤ).app S).symm (Iso.refl _))
  have h2 : DICT.chi S E = ∑ᶠ a : ℤ, (a.negOnePow : ℤ) * (hd S E a : ℤ) := by
    rw [← finsum_comp_equiv (Equiv.neg ℤ)]
    refine finsum_congr fun m => ?_
    rw [h1]; simp [Int.negOnePow_neg]
  rw [h2, finsum_eq_sum_of_support_subset (s := Finset.univ.image D.r), Finset.sum_comp (fun a : ℤ => (a.negOnePow : ℤ)) D.r]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← D.cnt a, nsmul_eq_mul, mul_comm]
  · intro a ha
    have h3 : hd S E a ≠ 0 := fun h => ha (by simp [h])
    rw [← D.cnt a] at h3
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨p, hp⟩

/-- **the class of the third object of the triangle of the twist** -/
theorem Dt_cls {S E F : C} {η : E ⟶ F} (D : Dt S E F η) : cls F = cls E - DICT.chi S E • cls S := by
  have hX : cls D.X = DICT.chi S E • cls S := by
    refine (cls_add.iso (((biproduct.isColimit _).coconePointUniqueUpToIso D.colim).symm : D.X ≅ ⨁ fun p => S⟦D.r p⟧)).trans ?_
    refine (addv_bi cls_add D.J fun p => S⟦D.r p⟧).trans ?_
    rw [← Dt_chi D, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => addv_shift cls_add S _
  have h : cls E = cls D.X + cls F := cls_add _ D.tri
  rw [h, hX, add_sub_cancel_left]

end Cat

section Main

open DN HEARTN SIMPLESN

variable [SIMPLESN.Dim] {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem shl (n : ℤ) : (shiftFunctor (DQN B SIMPLESN.NN) n).Linear ℂ := by
  let P := (VIII10C.DG.FinCoh (gamN B SIMPLESN.NN) ⊓ VIII10C.DG.KProj (gamN B SIMPLESN.NN))
  refine ⟨fun {X Y} f r => P.ι.map_injective ?_⟩
  have k : ∀ g : X ⟶ Y, P.ι.map (g⟦n⟧') = (P.ι.commShiftIso n).hom.app X ≫ (P.ι.map g)⟦n⟧' ≫ (P.ι.commShiftIso n).inv.app Y := fun g => by
    rw [← Functor.commShiftIso_hom_naturality_assoc]; simp
  rw [k, P.ι.map_smul, P.ι.map_smul, k, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- each simple object is `N`-spherical -/
theorem sph [DecidableEq B] (hQ : NoCirc B) {i : B} {S : DQN B SIMPLESN.NN} (hS : IsSimpleAtN SIMPLESN.NN i S) : Sph SIMPLESN.NN S := fun m => by
  classical
  have hN := SIMPLESN.hNN
  let T : B → DQN B SIMPLESN.NN := Function.update (fun j => SIMPLESN.So B j) i S
  have hT : Simples SIMPLESN.NN B T := fun j => by
    by_cases h : j = i
    · subst h; simp only [T, Function.update_self]; exact hS
    · simp only [T, Function.update_of_ne h]; exact SIMPLESN.isSimpleAt_So j
  have h := (k3b hQ).2.2 T hT i i m
  have e : T i = S := Function.update_self _ _ _
  rw [e] at h
  have c : Fintype.card (i ⟶ i) = 0 := Fintype.card_eq_zero_iff.2 (TWIST10.no_loop hQ i)
  rw [h, c]
  by_cases h0 : m = 0
  · simp [h0]
  by_cases h3 : m = SIMPLESN.NN
  · subst h3; rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · simp [h0, h3]

theorem gsn : GSN SIMPLESN.NN B := fun i hl => ⟨SIMPLESN.TW.JI i, fun a => LinearMap.mem_ker, fun S hS => SIMPLESN.TW.GP.gsd i hl S hS⟩

theorem k8a (hQ : NoCirc B) : K8a SIMPLESN.NN B := fun i S hS => by
  obtain ⟨Φ, hΦ⟩ := SIMPLESN.TW.KA.tw_So hQ i
  exact ⟨Φ, KTWIST.isTwist_iso (uniq' hQ (SIMPLESN.isSimpleAt_So i) hS).some hΦ⟩

theorem k8b (hQ : NoCirc B) : K8b SIMPLESN.NN B := fun i S S' Φ Φ' hS hS' h h' => (KTWIST.unitProof_K8 (DQN B SIMPLESN.NN)).1 S S' Φ Φ' (uniq' hQ hS hS') h h'

theorem twcl [DecidableEq B] (hQ : NoCirc B) : TWCL SIMPLESN.NN B := fun i S Φ hS h => by
  have := shl (B := B)
  obtain ⟨-, -, -, η, hη⟩ := h
  refine ⟨?_, fun E => ?_⟩
  · obtain ⟨D⟩ := exists_dt (hη S)
    exact SIMPLESN.K7.Dt_at_self D (sph hQ hS)
  · obtain ⟨D⟩ := exists_dt (hη E)
    exact Dt_cls D

end Main

open DN HEARTN in
theorem unit_dim [SIMPLESN.Dim] (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] :
    GSN SIMPLESN.NN B ∧ (NoCirc B → K8a SIMPLESN.NN B ∧ K8b SIMPLESN.NN B ∧ TWCL SIMPLESN.NN B) := ⟨gsn, fun hQ => ⟨k8a hQ, k8b hQ, twcl hQ⟩⟩

theorem unitProof_TWISTN : UNIT_TWISTN := fun N hN B _ _ _ _ => @unit_dim ⟨N, hN⟩ B _ _ _ _

end TWISTN

end
