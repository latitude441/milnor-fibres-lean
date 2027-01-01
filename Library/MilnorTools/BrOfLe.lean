/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.NegativeSimpleNotPos
public import Library.MilnorTools.MemFix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The number of the chart rays of a chamber that contains a new cell

HAND PROOF. Let `(L, u)` be a normal form at a factor `Q`, `q = z⁻¹ e_L`, `w = z⁻¹ u z`, and `E =
Fix(-w)`. The theorem `TDIM.dimch` states: if a chamber of `E` contains a relative interior point of
a new cell, then exactly `ρ(L, u)` of its rays are chart rays. It has one named hypothesis, `CF91`,
which is used only for the facts on walls; the other inputs are theorems of other files. Notation:
`J` is a colour class, `c_J` the product of its reflections, `Φ_G` the roots orthogonal to `q`, `Δ`
the simple roots of `Φ_G` for the middle chamber `x_m`, `m = ⌊h/2⌋` (`Dl`), `A ⊆ Δ` the roots of the
middle layer with the opposite sign (`MidA`), and `x* = -s_A c_J x` the star map (`sig`).

(1) Subsystems (`unitProof_DSYS`). The roots orthogonal to a set of vectors have, for each chamber,
simple roots that are the images of simple roots of `Q` under one element. A face of the subsystem
has the expected simple roots, a crossing of pairwise orthogonal walls acts by the product of the
reflections, dual vectors exist, and the closed chamber is a fundamental domain for the stabilizer.

(2) The bilinear form `E(x, y)` (`EF`, `unitProof_DEFM`). It has `E(x, y) + E(y, x) = (x, y)`, and
each class product exchanges its arguments. A set of roots is oriented if for each two roots both
values are at most 0 and one is 0 (`ORd`). The reflections in pairwise orthogonal sources, or sinks,
keep a set oriented; the sources become sinks.

(3) Faces of the cluster complex. If `α_i` is orthogonal to a face, every other simple root of the
orthogonal subsystem has the coordinate 0 at `i` (`unitProof_DZER`). It follows that these simple
roots are oriented (`unitProof_DSOR`): take a face of the smallest size for which this fails. It has
only positive roots, because a negative simple root reduces the claim to a smaller face. The claim
passes back along one step of the bipartite rotation (`oriented_of_step`), so all rotated faces fail
also and have only positive roots. This contradicts that each positive root becomes negative in a
full sweep.

(4) The star map (`unitProof_DMID`). The roots of `A` are pairwise orthogonal simple roots of `Δ`,
and the star map is an isometric involution that keeps `Δ` and `A`. A point of the domain `D_q` that
is fixed by the star map is in the chart cone `C_0` if and only if it is orthogonal to `A`.

(5) The chamber (`unitProof_DCHD`). The simple roots in `Δ` that are not orthogonal to the regular
vector `d` are fixed by the star map, their number is `dim E`, and they correspond one to one to the
rays of the chamber, by the dual basis. Let `Z` be the set of the other roots of `Δ`. On `Z` the
element `w` is minus the star map, up to an element of the group of `Z`. By (4), a ray is a chart
ray if and only if its root is not in `A`.

(6) Alternation (`unitProof_DALT`). Let `v` be the point of the new cell. The roots of `Δ`
orthogonal to `v` are oriented, by (3) and by a crossing of one layer at a time (`cross_step`), and
the roots of `A` are sinks. For two joined roots that are fixed by the star map, exactly one is in
`A`: both in `A` is excluded by orthogonality. If none is in `A`, then `E(x, y) = E(s_A x, s_A y) =
E(c_J x, c_J y) = E(y, x)`; one of the two values is 0, so both are 0 and `(x, y) = 0`.

(7) The trace (`unitProof_DTRC`). The trace of `c_J` is `|J'| - |J|`, `J'` the other class. In the
dual basis of `Δ` the diagonal entry at a root `a` is 1 if `a* = a ∈ A`, -1 if `a* = a ∉ A`, and 0
in the other cases, and `c_J` is 1 on the common kernel, which is `Fix(w)`. So `|J| - |J'| = -dim
Fix(w) + #{a* = a, a ∉ A} - #{a* = a, a ∈ A}`.

(8) The branch law (`unitProof_DBRF`). For normal forms
`2ρ = dim Fix(w) + dim Fix(-w) + |J| - |J'| - corr`. The law is transported from the standard parabolic subgroup to the frame. The term `corr`
is 0 except when a component of `Z` has a branch node, three arms with an odd number of nodes, and
`w` acts on it as an element of its group; then it is `-2` or `2` as the branch node of `Q` is in
`J` or not.

(9) The signed count on a tree (`unitProof_DCOL`). Let the signs alternate on the nodes of a tree
that an involution fixes, for a tree of even size with at most one node of degree 3. Then the sum of
the signs over the fixed nodes is 0, except when the involution is 1 and the three arms at the
branch node `b` are odd; then it is `-2 s(b)`. The proof counts the arms at the branch node, or at a
fixed node if there is no branch node, and uses the parity. Applied to the components of `Z` with
(6), this gives the difference of the two counts of (7) on `Z` (`unitProof_DZSM`).

(10) The sign (`unitProof_DMDF`). In the exceptional case the branch root is in `A` if and only if
the branch node `b` of `Q` is not in `J`. After a transport to the middle frame this is a statement
on positive roots with integer coefficients (`unitProof_DSGN`). It uses that the diagram is a tree
with at most one branch node and simple edges, and that some neighbour of `b` is an end node
(`unitProof_DGRM`), and that `h/2` is odd if and only if the opposition is trivial
(`unitProof_DMCL`). The last fact comes from a trace identity: `tr Z⁴ - tr Z²` is divisible by 4 for
an integer matrix `Z`, and this excludes a nontrivial opposition with `h/2` odd (`no_half`). If the
branch root is not in `A`, its three neighbours are simple roots of one class, and the end node next
to `b` has the class `K_0`, so `b` is in `J` (`nonsimple_sign`). If the branch root is a simple root
of `A` and `b` were in `J`, two of the three neighbours would meet the node at the same place. A
parity argument on the fixed nodes then shows that the two roots have the same support and all
coefficients 1, so they are equal, but they are orthogonal (`shared_contact_impossible`,
`simple_sign`).

(11) The count (`unitProof_DCNT`). Put the counts of (5), (7) and (9) into (8). By (10) the
correction of (9) is equal to `corr`, and the number of the rays whose root is not in `A` is `ρ`.
The last step moves the chamber by the element `h` of the frame (`unitProof_DIMCH`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace DIMC

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `m = ⌊h/2⌋`, `h` the Coxeter number. -/
noncomputable def mid (Q : CoxFactor) : ℕ := Q.chi.order / 2

/-- `c_J`, the product of the simple reflections of `J`. -/
noncomputable def cJ (Q : CoxFactor) (F : F16.Refl) : Q.G := Q.chi.prod (HXU06.jcol F)

open Classical in
/-- The form `E(x, y) = (1/2) Σ_i x_i y_i + Σ_(j ∈ J, k ∉ J) (α_j, α_k) x_j y_k` (the frame has `(α_i, α_i) = 1`). -/
noncomputable def EF (Q : CoxFactor) (F : F16.Refl) (x y : Q.B →₀ ℝ) : ℝ :=
  (∑ i, x i * y i) / 2 + ∑ j ∈ Finset.univ.filter (fun j => InJ Q F j), ∑ k ∈ Finset.univ.filter (fun k => ¬ InJ Q F k),
    bf Q (simpleRoot j) (simpleRoot k) * (x j * y k)

/-- The roots orthogonal to all vectors of `X`. -/
def RP (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) := {g | g ∈ roots Q.cs ∧ ∀ x ∈ X, bf Q g x = 0}

/-- The part of the set of roots `R` in the positive system `y Φ⁺`. -/
def PS (Q : CoxFactor) (y : Q.G) (R : Set (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) := {g | g ∈ R ∧ IsPosRoot Q (grp Q y⁻¹ g)}

/-- The SIMPLE elements of `P`: those that are no nonnegative combination of the others. -/
def Smp (Q : CoxFactor) (P : Set (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) := {a | a ∈ P ∧ a ∉ Submodule.span NNReal (P \ {a})}

/-- The product of the reflections in the roots of `A` (pairwise orthogonal roots, `(a, a) = 1`). -/
noncomputable def sA (Q : CoxFactor) (A : Set (Q.B →₀ ℝ)) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  x - ∑ᶠ a ∈ A, (2 * bf Q a x) • a

/-- `X` is ORIENTED: `E(x, y) ≤ 0`, `E(y, x) ≤ 0` and one of the two is `0`, for `x ≠ y` in `X`. -/
def ORd (Q : CoxFactor) (F : F16.Refl) (X : Set (Q.B →₀ ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → EF Q F x y ≤ 0 ∧ EF Q F y x ≤ 0 ∧ (EF Q F x y = 0 ∨ EF Q F y x = 0)

/-- `Δ`: the simple roots of `Φ_G ∩ x_m Φ⁺` (positive on `ε D_q`). -/
noncomputable def Dl (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  Smp Q (PS Q (xw Q F (mid Q)) (RSD.PhiG Q q))

/-- The middle set `A`: the `-g`, `g` a root of `Φ_G` inverted by `x_m` and not by `x_(h-1-m)` (for even `h` the layer `m`, for odd `h`
none). -/
noncomputable def MidA (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {a | -a ∈ RSD.PhiG Q q ∧ InInv Q (xw Q F (mid Q)) (-a) ∧ ¬ InInv Q (xw Q F (Q.chi.order - 1 - mid Q)) (-a)}

/-- The star map `x ↦ x* = -s_A c_J x`. -/
noncomputable def sig (Q : CoxFactor) (F : F16.Refl) (q x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  -(sA Q (MidA Q F q) (grp Q (cJ Q F) x))

/-- Two vectors are JOINED: different and not orthogonal. -/
def Jn (Q : CoxFactor) (x y : Q.B →₀ ℝ) : Prop := x ≠ y ∧ bf Q x y ≠ 0

/-- `C` is a connected component of `Z` for the relation `Jn`. -/
def IsCompS (Q : CoxFactor) (Z C : Set (Q.B →₀ ℝ)) : Prop :=
  C ⊆ Z ∧ C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ Z, Jn Q x y → y ∈ C) ∧
    ∀ D ⊆ C, D.Nonempty → (∀ x ∈ D, ∀ y ∈ C, Jn Q x y → y ∈ D) → D = C

/-- `C` is a component of `Z`, `b` has exactly three neighbours in `C`, and all components of `C - b` have an odd number of elements. -/
def OddShape (Q : CoxFactor) (Z C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ) : Prop :=
  IsCompS Q Z C ∧ b ∈ C ∧ {y | y ∈ C ∧ Jn Q b y}.ncard = 3 ∧ ∀ D, IsCompS Q (C \ {b}) D → Odd D.ncard

/-- `OddShape`, and `w` acts on the span of `C` as an element of the group of `C` (an element that fixes all vectors orthogonal to `C`). -/
def OddAt (Q : CoxFactor) (Z C : Set (Q.B →₀ ℝ)) (w : Q.G) (b : Q.B →₀ ℝ) : Prop :=
  OddShape Q Z C b ∧ ∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q w c = grp Q v c

/-- `b` is a BRANCH NODE of the diagram of `Q`: it has exactly three neighbours. -/
def Br (Q : CoxFactor) (b : Q.B) : Prop := {j | j ≠ b ∧ bf Q (simpleRoot b) (simpleRoot j) ≠ 0}.ncard = 3

/-- The opposition of `Q` is trivial: `w_0 α_i = -α_i` for all `i`. -/
def OppTriv (Q : CoxFactor) : Prop := ∀ i, F16.opp Q.cs Set.univ i = i

end DIMC

namespace DSYS

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- The simple roots of `R ∩ y Φ⁺`, `R` the roots orthogonal to `X`, are the images of some simple roots of `Q` under one element `g`, and every
root of `R ∩ y Φ⁺` is a nonnegative combination of them. -/
def DSYS_A : Prop :=
  ∀ (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y : Q.G), ∃ (g : Q.G) (I0 : Finset Q.B),
    Smp Q (PS Q y (RP Q X)) = (fun i => grp Q g (simpleRoot i)) '' (↑I0 : Set Q.B) ∧
    ∀ r ∈ PS Q y (RP Q X), ∃ c : Q.B → ℝ, (∀ i, 0 ≤ c i) ∧ r = ∑ i ∈ I0, c i • grp Q g (simpleRoot i)

/-- Faces: for `v` with `(a, v) ≥ 0` at the simple roots, the simple roots of the subsystem orthogonal to `v` are the simple roots orthogonal
to `v`. -/
def DSYS_B : Prop :=
  ∀ (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y : Q.G) (v : Q.B →₀ ℝ), (∀ a ∈ Smp Q (PS Q y (RP Q X)), 0 ≤ bf Q a v) →
    Smp Q (PS Q y (RP Q (insert v X))) = {a | a ∈ Smp Q (PS Q y (RP Q X)) ∧ bf Q a v = 0}

/-- Change of the chamber: if the roots `A` of `R` that are positive for `y` and negative for `y'` are pairwise orthogonal, they are simple for
`y`, and the simple roots for `y'` are the images under the product of their reflections. -/
def DSYS_C : Prop :=
  ∀ (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y y' : Q.G) (A : Set (Q.B →₀ ℝ)),
    A = {a | a ∈ PS Q y (RP Q X) ∧ IsNegRoot Q (grp Q y'⁻¹ a)} → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0) →
      A ⊆ Smp Q (PS Q y (RP Q X)) ∧ Smp Q (PS Q y' (RP Q X)) = sA Q A '' Smp Q (PS Q y (RP Q X))

/-- Dual vectors: every function on the simple roots is given by one vector of the span of `R`. -/
def DSYS_D : Prop :=
  ∀ (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y : Q.G),
    (∀ c : (Q.B →₀ ℝ) → ℝ, ∃ u ∈ Submodule.span ℝ (RP Q X), ∀ a ∈ Smp Q (PS Q y (RP Q X)), bf Q a u = c a) ∧
    ∀ u ∈ Submodule.span ℝ (RP Q X), (∀ a ∈ Smp Q (PS Q y (RP Q X)), bf Q a u = 0) → u = 0

/-- The closed chamber meets every orbit of the pointwise stabiliser of `X` at most once; an element of this stabiliser that maps the simple
roots to simple roots is `1`. -/
def DSYS_E : Prop :=
  ∀ (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y g : Q.G), (∀ x ∈ X, grp Q g x = x) →
    (∀ u, (∀ a ∈ Smp Q (PS Q y (RP Q X)), 0 ≤ bf Q a u) → (∀ a ∈ Smp Q (PS Q y (RP Q X)), 0 ≤ bf Q a (grp Q g u)) →
      grp Q g u = u) ∧
    ((∀ a ∈ Smp Q (PS Q y (RP Q X)), grp Q g a ∈ Smp Q (PS Q y (RP Q X))) → g = 1)

def UNIT_DSYS : Prop := DSYS_A ∧ DSYS_B ∧ DSYS_C ∧ DSYS_D ∧ DSYS_E

end DSYS

namespace DKIT

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

def DKIT_T : Prop :=
  ∀ (Q : CoxFactor), (SimpleGraph.fromRel fun i j : Q.B => bf Q (simpleRoot i) (simpleRoot j) ≠ 0).IsTree ∧
    (∀ i : Q.B, {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard ≤ 3) ∧ (∀ i j, Br Q i → Br Q j → i = j) ∧
    ∀ b, Br Q b → ∀ i j, i ≠ j → bf Q (simpleRoot i) (simpleRoot j) ≠ 0 → bf Q (simpleRoot i) (simpleRoot j) = -1 / 2

def DKIT_C : Prop :=
  ∀ (Q : CoxFactor) (b : Q.B), Br Q b → HasMinusOne Q → Q.chi.order % 4 ≠ 0

open Classical in
def DKIT_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (u : Q.G), IsNF Q L u 1 →
    2 * (rhoL Q F L u : ℤ) =
      (Module.finrank ℝ (LinearMap.ker (grp Q u - LinearMap.id)) : ℤ) +
      (Module.finrank ℝ (LinearMap.ker (grp Q u + LinearMap.id)) : ℤ) +
      ((Finset.univ.filter (fun j => InJ Q F j)).card : ℤ) - ((Finset.univ.filter (fun j => ¬ InJ Q F j)).card : ℤ) -
      (if ∃ C b, OddAt Q (Smp Q (PS Q 1 (RP Q {x | grp Q u x = x ∨ grp Q u x = -x}))) C u b then
        (if ∃ b, Br Q b ∧ InJ Q F b then -2 else 2) else 0)

def UNIT_DKIT : Prop := DSYS.DSYS_A → DKIT_T ∧ DKIT_C ∧ DKIT_B

end DKIT

namespace DEFM

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Step 6, first part: `E` is bilinear and `E(x, y) + E(y, x) = (x, y)`. -/
def DEFM_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ x x' y, EF Q F (x + x') y = EF Q F x y + EF Q F x' y) ∧ (∀ x y y', EF Q F x (y + y') = EF Q F x y + EF Q F x y') ∧
    (∀ (c : ℝ) x y, EF Q F (c • x) y = c * EF Q F x y ∧ EF Q F x (c • y) = c * EF Q F x y) ∧
    ∀ x y, EF Q F x y + EF Q F y x = bf Q x y

/-- (6.1). -/
def DEFM_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (i : Q.B) (y : Q.B →₀ ℝ),
    (¬ InJ Q F i → EF Q F (simpleRoot i) y = y i / 2 ∧ EF Q F y (simpleRoot i) = -(grp Q (HXRF.cK Q F) y) i / 2) ∧
    (InJ Q F i → EF Q F y (simpleRoot i) = y i / 2 ∧ EF Q F (simpleRoot i) y = -(grp Q (cJ Q F) y) i / 2)

/-- Both class products exchange the two arguments of `E`. -/
def DEFM_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (e : Bool) (x y : Q.B →₀ ℝ),
    EF Q F (grp Q (Q.chi.prod e) x) (grp Q (Q.chi.prod e) y) = EF Q F y x

/-- Step 7, the layer lemma: `p` in the layer `s`, `r ≠ p` a positive root in the layer `s` or a later one. -/
def DEFM_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (p r : Q.B →₀ ℝ), 1 ≤ s → s ≤ Q.chi.order → IsPosRoot Q r → p ≠ r →
    InInv Q (xw Q F s) p → ¬ InInv Q (xw Q F (s - 1)) p → ¬ InInv Q (xw Q F (s - 1)) r →
      0 ≤ EF Q F p r ∧ EF Q F r p ≤ 0

/-- Step 8, the source rule, for a set `A` of pairwise orthogonal sources of `X`, crossed together. -/
def DEFM_E : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (X A : Set (Q.B →₀ ℝ)), X ⊆ roots Q.cs → A ⊆ X →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0) → ORd Q F X → (∀ a ∈ A, ∀ y ∈ X, y ≠ a → EF Q F a y = 0) →
      ORd Q F (sA Q A '' X) ∧ (∀ a ∈ A, ∀ y ∈ sA Q A '' X, y ≠ -a → EF Q F y (-a) = 0) ∧
      ∀ x ∈ X \ A, ∀ y ∈ X \ A, EF Q F (sA Q A x) (sA Q A y) = EF Q F x y

/-- The same with sinks. -/
def DEFM_G : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (X A : Set (Q.B →₀ ℝ)), X ⊆ roots Q.cs → A ⊆ X →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0) → ORd Q F X → (∀ a ∈ A, ∀ y ∈ X, y ≠ a → EF Q F y a = 0) →
      ORd Q F (sA Q A '' X) ∧ (∀ a ∈ A, ∀ y ∈ sA Q A '' X, y ≠ -a → EF Q F (-a) y = 0) ∧
      ∀ x ∈ X \ A, ∀ y ∈ X \ A, EF Q F (sA Q A x) (sA Q A y) = EF Q F x y

def UNIT_DEFM : Prop := DEFM_A ∧ DEFM_B ∧ DEFM_C ∧ DEFM_D ∧ DEFM_E ∧ DEFM_G

end DEFM

namespace DZER

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- The zero lemma (step 10): `S` a face of the cluster complex, `Φ_S` the roots orthogonal to all `λ_a`, `a ∈ S`. If `α_i ∈ Φ_S`, every other simple
root `y` of `Φ_S ∩ Φ⁺` has `y_i = 0`. -/
def DZER_A : Prop :=
  ∀ (Q : CoxFactor), ∀ S ∈ gammaC Q.chi, ∀ i : Q.B, simpleRoot i ∈ RP Q (lam Q '' (↑S : Set (Q.B →₀ ℝ))) →
    ∀ y ∈ Smp Q (PS Q 1 (RP Q (lam Q '' (↑S : Set (Q.B →₀ ℝ))))), y ≠ simpleRoot i → y i = 0

def UNIT_DZER : Prop := WAL.WAL_A → WAL.WAL_B → DSYS.UNIT_DSYS → DZER_A

end DZER

namespace DSOR

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Lemma 2 (step 11): for every face `S` of the cluster complex the simple roots of `Φ_S ∩ Φ⁺` are oriented. -/
def DSOR_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl), ∀ S ∈ gammaC Q.chi,
    ORd Q F (Smp Q (PS Q 1 (RP Q (lam Q '' (↑S : Set (Q.B →₀ ℝ))))))

def UNIT_DSOR : Prop := DSYS.UNIT_DSYS → DEFM.UNIT_DEFM → DZER.DZER_A → DSOR_A

end DSOR

namespace DMID

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Steps 1 and 2: the middle set `A` consists of pairwise orthogonal simple roots of `Δ`; the star map is an isometric involution, minus an
element of `G`, and maps `Δ` to `Δ` and `A` to `A`; `ε D_q` is the closed chamber of `Δ`. -/
def DMID_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), FRC.QJ0 Q F q →
    MidA Q F q ⊆ Dl Q F q ∧ (∀ a ∈ MidA Q F q, ∀ b ∈ MidA Q F q, a ≠ b → bf Q a b = 0) ∧
    (∀ x, sig Q F q (sig Q F q x) = x) ∧ (∀ x y, bf Q (sig Q F q x) (sig Q F q y) = bf Q x y) ∧
    (∃ g : Q.G, grp Q g q = q ∧ ∀ x, sig Q F q x = -grp Q g x) ∧
    (∀ a ∈ Dl Q F q, sig Q F q a ∈ Dl Q F q) ∧ (∀ a ∈ MidA Q F q, sig Q F q a ∈ MidA Q F q) ∧
    ∀ v, v ∈ RSD.Dq Q F q ↔ v ∈ Submodule.span ℝ (RSD.PhiG Q q) ∧ ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a v

/-- Step 3 (Lemma 1): a point of `D_q` fixed by the star map is in `C_0` iff it is orthogonal to `A`. -/
def DMID_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), FRC.QJ0 Q F q → ∀ v ∈ RSD.Dq Q F q, sig Q F q v = v →
    (v ∈ FRC.C0v Q F ↔ ∀ a ∈ MidA Q F q, bf Q a v = 0)

def UNIT_DMID : Prop := SLC.UNIT_SLC → RSD.RSD_2 → DSYS.UNIT_DSYS → DMID_A ∧ DMID_B

end DMID

namespace DCHD

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Step 4: `w` elliptic, `d` regular in `E = Fix(-w)`, its chamber inside `D_q`. (1) The simple roots not orthogonal to `d` are fixed by the star map.
(2) They are in bijection with the rays of the chamber; a ray is fixed by the star map. (3) Their number is `dim E`. (4) The simple roots
orthogonal to `d` are the simple roots of the subsystem of the roots orthogonal to `Fix(w)` and `Fix(-w)`. (5) `w = -* z` with `z` in the group of
the latter. -/
def DCHD_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q w → ∀ d, CHT.RegE Q q w d →
    (∀ x ∈ CHT.ChE Q q w d, x ∈ RSD.Dq Q F q) →
      (∀ a ∈ Dl Q F q, bf Q a d ≠ 0 → sig Q F q a = a) ∧
      (∀ k r, CHT.IsRays Q q w d k r → ∃ e : Fin k → (Q.B →₀ ℝ), Function.Injective e ∧
        Set.range e = {a | a ∈ Dl Q F q ∧ bf Q a d ≠ 0} ∧
        ∀ i, r i ∈ RSD.Dq Q F q ∧ sig Q F q (r i) = r i ∧ ∀ b ∈ Dl Q F q, bf Q b (r i) ≠ 0 ↔ b = e i) ∧
      Module.finrank ℝ (LinearMap.ker (grp Q w + LinearMap.id)) = {a | a ∈ Dl Q F q ∧ bf Q a d ≠ 0}.ncard ∧
      {a | a ∈ Dl Q F q ∧ bf Q a d = 0} =
        Smp Q (PS Q (xw Q F (mid Q)) (RP Q {x | grp Q w x = x ∨ grp Q w x = -x})) ∧
      ∃ z : Q.G, (∀ x, (∀ b ∈ Dl Q F q, bf Q b d = 0 → bf Q b x = 0) → grp Q z x = x) ∧
        ∀ x, grp Q w x = -sig Q F q (grp Q z x)

def UNIT_DCHD : Prop := RSD.RSD_2 → DSYS.UNIT_DSYS → DMID.DMID_A → DCHD_A

end DCHD

namespace DALT

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Steps 5, 12 and 13. `T` a face of non-N atoms realised by the elliptic `w` and new, `v` in the relative interior of the cone of its `M_a`. (1) `v`
is in `D_q` and `A` is orthogonal to `v`. (2) The simple roots of `Δ` orthogonal to `v` are oriented and the elements of `A` are sinks. (3) ALTERNATION:
of two joined simple roots of `Δ` that are orthogonal to `v` and fixed by the star map, exactly one is in `A`. -/
def DALT_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q w →
    ∀ T, HXU06.IsOmFace Q F T → FRC.RealAt Q F w T → REA.NewT Q q T →
      ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → ∀ v, v = ∑ a ∈ T, t a • Mv Q F a →
        v ∈ RSD.Dq Q F q ∧ (∀ a ∈ MidA Q F q, bf Q a v = 0) ∧
        ORd Q F {a | a ∈ Dl Q F q ∧ bf Q a v = 0} ∧
        (∀ a ∈ MidA Q F q, ∀ y ∈ Dl Q F q, bf Q y v = 0 → y ≠ a → EF Q F y a = 0) ∧
        ∀ x ∈ Dl Q F q, ∀ y ∈ Dl Q F q, bf Q x v = 0 → bf Q y v = 0 → sig Q F q x = x → sig Q F q y = y → Jn Q x y →
          (x ∈ MidA Q F q ↔ y ∉ MidA Q F q)

def UNIT_DALT : Prop :=
  SLC.UNIT_SLC → RSD.RSD_2 → FRC.FRC_A → FRC.FRC_B → FRC.FRC_C → DSYS.UNIT_DSYS → DEFM.UNIT_DEFM → DSOR.DSOR_A →
    DMID.DMID_A → DALT_A

end DALT

namespace DTRC

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

open Classical in
/-- The trace formula (step 14): `|J| - |J'| = -dim Fix(w) + #{a ∈ Δ : a* = a, a ∉ A} - #{a ∈ Δ : a* = a, a ∈ A}`, `w` elliptic. -/
def DTRC_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q w →
    ((Finset.univ.filter (fun j => InJ Q F j)).card : ℤ) - ((Finset.univ.filter (fun j => ¬ InJ Q F j)).card : ℤ) =
      -(Module.finrank ℝ (LinearMap.ker (grp Q w - LinearMap.id)) : ℤ) +
        ({a | a ∈ Dl Q F q ∧ sig Q F q a = a ∧ a ∉ MidA Q F q}.ncard : ℤ) -
        ({a | a ∈ Dl Q F q ∧ sig Q F q a = a ∧ a ∈ MidA Q F q}.ncard : ℤ)

def UNIT_DTRC : Prop := DSYS.UNIT_DSYS → DMID.DMID_A → DTRC_A

end DTRC

namespace DBRF

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- A normal form gives an elliptic element: `g0 = z⁻¹ u z` is elliptic in the stabiliser of `q = z⁻¹ e_L`. -/
def DBRF_A : Prop :=
  ∀ (Q : CoxFactor) (L : Finset Q.B) (u z : Q.G), IsNF Q L u 1 → FRC.Ell Q (qv Q L z) (vpr Q u z)

open Classical in
/-- The branch law on the frame: with `w = z⁻¹ u z` and `Z` the simple roots of `R ∩ y Φ⁺`, `R` the roots orthogonal to `Fix(w)` and `Fix(-w)`:
`2 ρ = dim Fix(w) + dim Fix(-w) + |J| - |J'| - corr`; `corr = 0` unless `OddAt` holds for a component of `Z`, and then `-2` if the branch node of `Q` is in
`J` and `2` if not. -/
def DBRF_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (u z y : Q.G), IsNF Q L u 1 →
    2 * (rhoL Q F L u : ℤ) =
      (Module.finrank ℝ (LinearMap.ker (grp Q (vpr Q u z) - LinearMap.id)) : ℤ) +
      (Module.finrank ℝ (LinearMap.ker (grp Q (vpr Q u z) + LinearMap.id)) : ℤ) +
      ((Finset.univ.filter (fun j => InJ Q F j)).card : ℤ) - ((Finset.univ.filter (fun j => ¬ InJ Q F j)).card : ℤ) -
      (if ∃ C b, OddAt Q (Smp Q (PS Q y (RP Q {x | grp Q (vpr Q u z) x = x ∨ grp Q (vpr Q u z) x = -x}))) C (vpr Q u z) b then
        (if ∃ b, Br Q b ∧ InJ Q F b then -2 else 2) else 0)

def UNIT_DBRF : Prop := DSYS.UNIT_DSYS → DKIT.DKIT_T → DKIT.DKIT_B → DBRF_A ∧ DBRF_B

end DBRF

namespace DGRM

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- The diagram of `Q`: the nodes `i ≠ j` are joined iff `(α_i, α_j) ≠ 0`. -/
def Gr (Q : CoxFactor) : SimpleGraph Q.B := SimpleGraph.fromRel fun i j => bf Q (simpleRoot i) (simpleRoot j) ≠ 0

/-- The diagram is a tree, every node has at most three neighbours, at most one node has three; if there is a branch node `b`, all edges are
simple, and some neighbour of `b` has no other neighbour (there is no diagram with three arms of two nodes). -/
def DGRM_A : Prop :=
  ∀ (Q : CoxFactor), (Gr Q).IsTree ∧ (∀ i, ((Gr Q).neighborSet i).ncard ≤ 3) ∧ (∀ i j, Br Q i → Br Q j → i = j) ∧
    ∀ b, Br Q b → (∀ i j, (Gr Q).Adj i j → bf Q (simpleRoot i) (simpleRoot j) = -1 / 2) ∧
      ∃ c, (Gr Q).Adj b c ∧ ∀ j, (Gr Q).Adj c j → j = b

/-- A component with a branch node and three arms with an odd number of nodes has `-1` in its group. -/
def DGRM_B : Prop :=
  ∀ (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y : Q.G) (C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ),
    OddShape Q (Smp Q (PS Q y (RP Q X))) C b →
      ∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q v c = -c

def UNIT_DGRM : Prop := DSYS.UNIT_DSYS → DKIT.DKIT_T → DGRM_A ∧ DGRM_B

end DGRM

namespace DMCL

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- The middle class of a diagram with a branch node: `h` is even, and `h/2` is odd iff the opposition is trivial. -/
def DMCL_A : Prop :=
  ∀ (Q : CoxFactor) (b : Q.B), Br Q b → Q.chi.order % 2 = 0 ∧ (OppTriv Q ↔ Q.chi.order / 2 % 2 = 1)

def UNIT_DMCL : Prop := DKIT.DKIT_T → DKIT.DKIT_C → DMCL_A

end DMCL

namespace DSGN

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- The class `K_0`: the complement of `J` if the opposition is trivial, else `J`. -/
def K0 (Q : CoxFactor) (F : F16.Refl) (k : Q.B) : Prop := (OppTriv Q ∧ ¬ InJ Q F k) ∨ (¬ OppTriv Q ∧ InJ Q F k)

/-- The star map in the middle frame: `y ↦ c_(K_0 - A)(y')`, `'` the opposition on the simple roots. -/
noncomputable def tau (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (y : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  sA Q (simpleRoot '' {k | K0 Q F k ∧ k ∉ A}) (Finsupp.mapDomain (F16.opp Q.cs Set.univ) y)

/-- Lemma 5 (step 16) in the middle frame, without `q` and the cells. `b` the branch node of `Q`, `A` a set of nodes of the class `K_0`; `y` a positive
root joined to the three pairwise orthogonal positive roots `z 0, z 1, z 2`; all four fixed by `tau`; their coefficients at `k ∈ A` are `0` unless the
root is `α_k`; of `y` and `z t` exactly one is an `α_k`, `k ∈ A`. Then `y` is an `α_k`, `k ∈ A`, iff `b` is not in `J`. -/
def DSGN_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (b : Q.B), Br Q b → ∀ A : Set Q.B, (∀ k ∈ A, K0 Q F k) →
    ∀ (y : Q.B →₀ ℝ) (z : Fin 3 → (Q.B →₀ ℝ)), IsPosRoot Q y → (∀ t, IsPosRoot Q (z t)) →
      (∀ t, bf Q y (z t) < 0) → (∀ s t, s ≠ t → bf Q (z s) (z t) = 0) →
      tau Q F A y = y → (∀ t, tau Q F A (z t) = z t) →
      (∀ k ∈ A, y ≠ simpleRoot k → y k = 0) → (∀ t, ∀ k ∈ A, z t ≠ simpleRoot k → (z t) k = 0) →
      (∀ t, (∃ k ∈ A, y = simpleRoot k) ↔ ¬ ∃ k ∈ A, z t = simpleRoot k) →
        ((∃ k ∈ A, y = simpleRoot k) ↔ ¬ InJ Q F b)

def UNIT_DSGN : Prop := DGRM.DGRM_A → DSGN_A

end DSGN

namespace DMDF

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Lemma 5 (the sign): `Q` has the branch node `b`; `y ∈ Δ` is joined to three different `z t ∈ Δ`, all four are fixed by the star map, the elements
of `A` are sinks for them, and of `y` and `z t` exactly one is in `A`. Then `y ∈ A` iff `b ∉ J`. -/
def DMDF_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (b : Q.B), Br Q b → ∀ q, FRC.QJ0 Q F q →
    ∀ y ∈ Dl Q F q, ∀ z : Fin 3 → (Q.B →₀ ℝ), Function.Injective z → (∀ t, z t ∈ Dl Q F q) → (∀ t, Jn Q y (z t)) →
      sig Q F q y = y → (∀ t, sig Q F q (z t) = z t) →
      (∀ a ∈ MidA Q F q, (y ≠ a → EF Q F y a = 0) ∧ ∀ t, z t ≠ a → EF Q F (z t) a = 0) →
      (∀ t, y ∈ MidA Q F q ↔ z t ∉ MidA Q F q) → (y ∈ MidA Q F q ↔ ¬ InJ Q F b)

def UNIT_DMDF : Prop :=
  SLC.UNIT_SLC → DSYS.UNIT_DSYS → DEFM.UNIT_DEFM → DMID.DMID_A → DGRM.DGRM_A → DMCL.DMCL_A → DSGN.DSGN_A → DMDF_A

end DMDF

namespace DCOL

/-- The colour count (step 15), by shape. `G` a finite tree with degrees at most 3 and at most one node of degree 3, `κ` an automorphism with
`κ² = 1`, an even number of nodes, `s` a sign on the nodes that alternates along the edges between nodes fixed by `κ`. If `κ = 1` and there is a node
`b` of degree 3 with three arms with an odd number of nodes, the sum of the signs is `-2 s(b)`. In all other cases the sum of the signs over
the nodes fixed by `κ` is `0`. The arm of a neighbour `c` of `b` is the set of the nodes nearer to `c` than to `b`. -/
def DCOL_A : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree → (∀ v, (G.neighborSet v).ncard ≤ 3) →
    (∀ v v', (G.neighborSet v).ncard = 3 → (G.neighborSet v').ncard = 3 → v = v') →
    ∀ κ : Equiv.Perm V, (∀ a b, G.Adj (κ a) (κ b) ↔ G.Adj a b) → (∀ a, κ (κ a) = a) → Even (Fintype.card V) →
      ∀ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) → (∀ a b, κ a = a → κ b = b → G.Adj a b → s a = -s b) →
        (∀ b, (G.neighborSet b).ncard = 3 → (∀ c, G.Adj b c → Odd {v | G.dist c v < G.dist b v}.ncard) → κ = 1 →
          ∑ v, s v = -2 * s b) ∧
        ((¬ ∃ b, (G.neighborSet b).ncard = 3 ∧ (∀ c, G.Adj b c → Odd {v | G.dist c v < G.dist b v}.ncard) ∧ κ = 1) →
          ∑ v ∈ Finset.univ.filter (fun v => κ v = v), s v = 0)

def UNIT_DCOL : Prop := DCOL_A

end DCOL

namespace DZSM

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- Step 15 on the frame. `w` elliptic, `d` regular in `Fix(-w)`, its chamber inside `D_q`, `Z` the simple roots of `Δ` orthogonal to `d`. Suppose that of two joined
elements of `Z` fixed by the star map exactly one is in `A`. (1) If `OddAt` holds for no component of `Z`, then `Z` has as many fixed elements
outside `A` as in `A`. (2) If it holds for `C` and `b`, the difference is `2` for `b ∈ A` and `-2` for `b ∉ A`, and `b` and its neighbours in `C` are fixed. -/
def DZSM_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q w → ∀ d, CHT.RegE Q q w d →
    (∀ x ∈ CHT.ChE Q q w d, x ∈ RSD.Dq Q F q) → ∀ Z, Z = {a | a ∈ Dl Q F q ∧ bf Q a d = 0} →
      (∀ x ∈ Z, ∀ y ∈ Z, sig Q F q x = x → sig Q F q y = y → Jn Q x y → (x ∈ MidA Q F q ↔ y ∉ MidA Q F q)) →
        ((¬ ∃ C b, OddAt Q Z C w b) →
          ({a | a ∈ Z ∧ sig Q F q a = a ∧ a ∉ MidA Q F q}.ncard : ℤ) - {a | a ∈ Z ∧ sig Q F q a = a ∧ a ∈ MidA Q F q}.ncard = 0) ∧
        ∀ C b, OddAt Q Z C w b →
          (b ∈ MidA Q F q →
            ({a | a ∈ Z ∧ sig Q F q a = a ∧ a ∉ MidA Q F q}.ncard : ℤ) - {a | a ∈ Z ∧ sig Q F q a = a ∧ a ∈ MidA Q F q}.ncard = 2) ∧
          (b ∉ MidA Q F q →
            ({a | a ∈ Z ∧ sig Q F q a = a ∧ a ∉ MidA Q F q}.ncard : ℤ) - {a | a ∈ Z ∧ sig Q F q a = a ∧ a ∈ MidA Q F q}.ncard = -2) ∧
          ∀ x ∈ C, (x = b ∨ Jn Q b x) → sig Q F q x = x

def UNIT_DZSM : Prop :=
  DSYS.UNIT_DSYS → DMID.DMID_A → DCHD.DCHD_A → DGRM.DGRM_A → DGRM.DGRM_B → DCOL.DCOL_A → DZSM_A

end DZSM

namespace DCNT

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

/-- The count at a frame (section 5): a chamber of `E = Fix(-w)` inside `D_q` that contains a relative interior point of a new cell realised by `w`
has exactly `ρ` rays in `C_0`. -/
def DCNT_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (u z : Q.G), IsNF Q L u 1 → FRC.QJ0 Q F (qv Q L z) →
    ∀ d, CHT.RegE Q (qv Q L z) (vpr Q u z) d → (∀ x ∈ CHT.ChE Q (qv Q L z) (vpr Q u z) d, x ∈ RSD.Dq Q F (qv Q L z)) →
      ∀ T, HXU06.IsOmFace Q F T → FRC.RealAt Q F (vpr Q u z) T → REA.NewT Q (qv Q L z) T →
        ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → ∑ a ∈ T, t a • Mv Q F a ∈ CHT.ChE Q (qv Q L z) (vpr Q u z) d →
          ∀ k r, CHT.IsRays Q (qv Q L z) (vpr Q u z) d k r → {i | r i ∈ FRC.C0v Q F}.ncard = rhoL Q F L u

def UNIT_DCNT : Prop :=
  DSYS.UNIT_DSYS → DMID.DMID_A → DMID.DMID_B → DCHD.DCHD_A → DALT.DALT_A → DTRC.DTRC_A → (DBRF.DBRF_A ∧ DBRF.DBRF_B) → DGRM.DGRM_A →
    DZSM.DZSM_A → DMDF.DMDF_A → DCNT_A

end DCNT

namespace DIMCH

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- DIM-CH. `(L, u)` a normal form, `q = z⁻¹ e_L` orthogonal to all `α_j`, `j ∈ J`, `g0 = z⁻¹ u z`, `E = Fix(-g0)`. If a chamber of `E` (given by its regular vector `d`, with
the rays `r` and a frame `h`) contains a relative interior point of a lifted new cell (`T` a face of non-N atoms, realised at `h' ∈ G`, new), then exactly
`ρ = dim K + 1` of its rays are chart rays. -/
def DIMCH_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (u z : Q.G), IsNF Q L u 1 → FRC.QJ0 Q F (qv Q L z) →
    ∀ d, CHT.RegE Q (qv Q L z) (vpr Q u z) d → ∀ h, CHT.Frame Q F (qv Q L z) (vpr Q u z) d h →
      ∀ h' : Q.G, grp Q h' (qv Q L z) = qv Q L z →
        ∀ T, HXU06.IsOmFace Q F T → FRC.RealAt Q F (h'⁻¹ * vpr Q u z * h') T → REA.NewT Q (qv Q L z) T →
          ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) →
            grp Q h' (∑ a ∈ T, t a • Mv Q F a) ∈ CHT.ChE Q (qv Q L z) (vpr Q u z) d →
              ∀ k r, CHT.IsRays Q (qv Q L z) (vpr Q u z) d k r → {i | CHT.ChartRay Q F h k r i}.ncard = rhoL Q F L u

def UNIT_DIMCH : Prop := DBRF.DBRF_A → CHT.CHT_F → DCNT.DCNT_A → DIMCH_A

end DIMCH

open HXSUMIDAux (finite_diagram_tree simply_laced_of_branch neighborsIn branchLaw swapDiagram tree_path_or_triod comp_subset comp_connected hasCorrectionBranch correction_as_test correction_component_diagram path_image)

namespace HXDKITAux

open F1 F16 F18 HXRF RSIDE DIMC L65C31 LSC31U LSSUMID HXSUMFRAux

open scoped RealInnerProductSpace

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

attribute [local instance] HXSUMFRAux.geomNorm HXSUMFRAux.geomInner

theorem adj_iff' (Q : CoxFactor) (i j : Q.B) :
    (diagram (α Q)).Adj i j ↔ i ≠ j ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := Iff.rfl

theorem bf_comm (Q : CoxFactor) (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x := F16.Glue.geometricForm_comm x y

theorem graph_eq (Q : CoxFactor) :
    (SimpleGraph.fromRel fun i j : Q.B => bf Q (simpleRoot i) (simpleRoot j) ≠ 0) = diagram (α Q) := by
  ext i j
  rw [SimpleGraph.fromRel_adj, adj_iff']
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, h1⟩
    · exact ⟨h, by rwa [bf_comm]⟩
  · rintro ⟨h, h1⟩
    exact ⟨h, Or.inl h1⟩

theorem nbr_card (Q : CoxFactor) (i : Q.B) :
    {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard = (neighborsIn (α Q) (frameDiagram Q).D i).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  have : j ∈ (neighborsIn (α Q) (frameDiagram Q).D i) ↔ (diagram (α Q)).Adj i j := by
    unfold neighborsIn
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ j)
  rw [Finset.mem_coe, this, adj_iff']
  exact and_congr_left fun _ => ne_comm

theorem path_deg {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {η : Type} {β : η → V} {D : Finset η}
    (h : IsPathDiagram β D) {i : η} (hi : i ∈ D) : (neighborsIn β D i).card ≤ 2 := by
  classical
  obtain ⟨l, nd, mem, edge⟩ := h
  obtain ⟨a, ha⟩ := List.get_of_mem ((mem i).2 hi)
  let f : η → ℕ := fun x => l.idxOf x
  have sub : (neighborsIn β D i).image f ⊆ {a.val - 1, a.val + 1} := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
    have hx' := Finset.mem_filter.1 hx
    obtain ⟨c, hc⟩ := List.get_of_mem ((mem x).2 hx'.1)
    have fx : f x = c.val := by
      rw [← hc]
      exact List.Nodup.idxOf_getElem nd c.val c.isLt
    rw [fx]
    have ad : (diagram β).Adj (l.get a) (l.get c) := by rw [ha, hc]; exact hx'.2
    rcases lt_trichotomy a.val c.val with h1 | h1 | h1
    · have := (edge a c h1).1 ad
      simp [← this]
    · exact absurd (congrArg l.get (Fin.ext h1)) ad.1
    · have := (edge c a h1).1 ad.symm
      simp [← this]
  have inj : Set.InjOn f (neighborsIn β D i : Set η) := by
    intro x hx y hy e
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    exact (List.idxOf_inj ((mem x).2 hx')).1 e
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem not_path (Q : CoxFactor) {b : Q.B} (hb : Br Q b) : ¬ IsPathDiagram (α Q) (frameDiagram Q).D := by
  intro h
  have h1 := path_deg h (Finset.mem_univ b)
  have h2 : {j | j ≠ b ∧ bf Q (simpleRoot b) (simpleRoot j) ≠ 0}.ncard = 3 := hb
  rw [nbr_card] at h2
  omega

theorem partT : DKIT.DKIT_T := by
  classical
  intro Q
  obtain ⟨t1, t2, t3⟩ := finite_diagram_tree (frameDiagram Q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [graph_eq]
    let iso : ((diagram (α Q)).induce ((frameDiagram Q).D : Set Q.B)) ≃g diagram (α Q) :=
      { toEquiv := ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
        map_rel_iff' := Iff.rfl }
    exact iso.isTree_iff.1 t1
  · intro i
    rw [nbr_card]
    exact t2 i (Finset.mem_univ i)
  · intro i j hi hj
    have hi' : {k | k ≠ i ∧ bf Q (simpleRoot i) (simpleRoot k) ≠ 0}.ncard = 3 := hi
    have hj' : {k | k ≠ j ∧ bf Q (simpleRoot j) (simpleRoot k) ≠ 0}.ncard = 3 := hj
    rw [nbr_card] at hi' hj'
    exact t3 i (Finset.mem_univ i) j (Finset.mem_univ j) hi' hj'
  · intro b hb i j hne hij
    have h := simply_laced_of_branch (frameDiagram Q) (not_path Q hb) i (Finset.mem_univ i) j (Finset.mem_univ j) ⟨hne, hij⟩
    have h' : 2 * bf Q (simpleRoot i) (simpleRoot j) = -1 := h
    linarith

theorem colourWord_eq (Q : CoxFactor) (F : Refl) :
    colourWord (α Q) (col Q F) = grp Q (Q.chi.prod (HXU06.jcol F)) := by
  classical
  unfold colourWord
  rw [word_eq]
  congr 1
  unfold CoxeterSystem.wordProd Bicolouring.prod
  have hs : (Finset.univ.filter fun i => Q.chi.colour i = HXU06.jcol F) = col Q F := by
    ext i
    rw [mem_col, Finset.mem_filter]
    cases F <;> simp [InJ, HXU06.jcol]
  have hc : ∀ (s t : Finset Q.B) (_ : s = t) (c : (s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)),
      ((t.toList).map Q.cs.simple).prod = s.noncommProd Q.cs.simple c := by
    rintro s _ rfl c
    have e : s.val.map Q.cs.simple = ↑(s.toList.map Q.cs.simple) := by rw [← Multiset.map_coe, Finset.coe_toList]
    unfold Finset.noncommProd
    have key : ∀ (m : Multiset Q.G) (l : List Q.G) (h : m = ↑l) (c : {x | x ∈ m}.Pairwise Commute), l.prod = m.noncommProd c := by
      rintro _ l rfl c
      exact (Multiset.noncommProd_coe l c).symm
    exact key _ _ e _
  exact hc _ _ hs _

theorem partC : DKIT.DKIT_C := by
  intro Q b hb hneg
  obtain ⟨w, hw⟩ := hneg
  have central : HasNegOneIn (α Q) (frameDiagram Q).D :=
    ⟨grp Q w, (inW_iff Q _ _).2 ⟨w, by
      change w ∈ parabolic Q.cs ↑(Finset.univ : Finset Q.B)
      rw [Finset.coe_univ, F16.Glue.parabolic_univ]
      exact Subgroup.mem_top _, rfl⟩, fun v _ => hw v⟩
  have h := HXSUMIDAux.central_branched_order (frameDiagram Q) (not_path Q hb) central
  change orderOf (colourWord (α Q) (col Q .SR) * colourWord (α Q) (col Q .S)) % 4 ≠ 0 at h
  rw [colourWord_eq, colourWord_eq] at h
  have e : grp Q (Q.chi.prod (HXU06.jcol .SR)) * grp Q (Q.chi.prod (HXU06.jcol .S)) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false) :=
    (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) _ _).symm
  rw [e, orderOf_injective _ (F16.Glue.geometricRepresentation_injective Q.cs)] at h
  exact h

theorem bf_grp (Q : CoxFactor) (g : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q g x) (grp Q g y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

theorem grp_mul (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) : grp Q (a * b) x = grp Q a (grp Q b x) := by
  unfold grp
  rw [map_mul]
  rfl

theorem grp_one (Q : CoxFactor) (x : Q.B →₀ ℝ) : grp Q 1 x = x := by
  unfold grp
  rw [map_one]
  rfl

theorem grp_inv (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g⁻¹ (grp Q g x) = x := by
  rw [← grp_mul, inv_mul_cancel, grp_one]

theorem grp_inv' (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g (grp Q g⁻¹ x) = x := by
  rw [← grp_mul, mul_inv_cancel, grp_one]

/-- The kit reflection of the root `g α_i` is the action of `g s_i g⁻¹`. -/
theorem sref_root (Q : CoxFactor) (g : Q.G) (i : Q.B) :
    sref (grp Q g (simpleRoot i) : Space Q) = grp Q (g * Q.cs.simple i * g⁻¹) := by
  apply LinearMap.ext
  intro x
  rw [grp_mul, grp_mul]
  have h1 : grp Q (Q.cs.simple i) (grp Q g⁻¹ x) = grp Q g⁻¹ x - (2 * bf Q (simpleRoot i) (grp Q g⁻¹ x)) • simpleRoot i :=
    F16.Glue.geometricRepresentation_simple_apply Q.cs i _
  rw [h1, map_sub, map_smul, grp_inv']
  have h2 : bf Q (simpleRoot i) (grp Q g⁻¹ x) = bf Q (grp Q g (simpleRoot i)) x := by
    rw [← bf_grp Q g, grp_inv']
  have h3 : bf Q (grp Q g (simpleRoot i)) (grp Q g (simpleRoot i)) = 1 := by
    rw [bf_grp]
    exact F16.Glue.geometricForm_simpleRoot_self i
  change x - (2 * bf Q (grp Q g (simpleRoot i)) x / bf Q (grp Q g (simpleRoot i)) (grp Q g (simpleRoot i))) •
    grp Q g (simpleRoot i) = _
  rw [h3, div_one, h2]

theorem inW_to (Q : CoxFactor) (C : Set (Space Q)) (hC : ∀ c ∈ C, c ∈ roots Q.cs) {w : Module.End ℝ (Space Q)}
    (h : InW (id : Space Q → Space Q) C w) :
    ∃ v : Q.G, w = grp Q v ∧ ∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x := by
  obtain ⟨l, hl, rfl⟩ := h
  induction l with
  | nil => exact ⟨1, LinearMap.ext fun x => (grp_one Q x).symm, fun x _ => grp_one Q x⟩
  | cons c l ih =>
    obtain ⟨v, hv, hf⟩ := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    have hc := hl c List.mem_cons_self
    obtain ⟨g, i, hg⟩ := hC c hc
    have hg' : grp Q g (simpleRoot i) = c := hg
    have e := sref_root Q g i
    rw [hg'] at e
    refine ⟨g * Q.cs.simple i * g⁻¹ * v, ?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.prod_cons, hv]
      apply LinearMap.ext
      intro x
      rw [grp_mul]
      change sref c (grp Q v x) = _
      rw [e]
    · rw [grp_mul, hf x hx, ← e]
      change x - (2 * bf Q c x / bf Q c c) • c = x
      rw [hx c hc]
      simp

theorem eL_pair' (Q : CoxFactor) (L : Finset Q.B) (i : Q.B) : bf Q (simpleRoot i) (eL Q L) = if i ∈ L then 0 else 1 := by
  classical
  rw [bf_comm, eL_pair Q L (fun m => U09b2Aux.omega_exists Q m) i]

theorem to_inW (Q : CoxFactor) (g v : Q.G) (I1 : Finset Q.B)
    (hv : ∀ x, (∀ i ∈ I1, bf Q (grp Q g (simpleRoot i)) x = 0) → grp Q v x = x) :
    InW (id : Space Q → Space Q) ((fun i => grp Q g (simpleRoot i)) '' (↑I1 : Set Q.B)) (grp Q v) := by
  classical
  have h1 : grp Q v (grp Q g (eL Q I1)) = grp Q g (eL Q I1) := by
    apply hv
    intro i hi
    rw [bf_grp, eL_pair', if_pos hi]
  have h2 : grp Q (g⁻¹ * v * g) (eL Q I1) = eL Q I1 := by
    rw [grp_mul, grp_mul, h1, grp_inv]
  have h3 : g⁻¹ * v * g ∈ parabolic Q.cs (Set.univ ∩ {i | F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (eL Q I1) = 0}) := by
    refine (F73.Bridge.pfd_stab Q.cs (J := Set.univ) (fun j _ => ?_) (by rw [F16.Glue.parabolic_univ]; exact Subgroup.mem_top _)).1 h2
    change 0 ≤ bf Q (simpleRoot j) (eL Q I1)
    rw [eL_pair']
    split_ifs <;> norm_num
  obtain ⟨l, hl, hw⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).1 h3
  have key : ∀ l : List Q.B, grp Q (g * Q.cs.wordProd l * g⁻¹) =
      ((l.map fun i => (grp Q g (simpleRoot i) : Space Q)).map fun c => sref (id c)).prod := by
    intro l
    induction l with
    | nil =>
      apply LinearMap.ext
      intro x
      simp [grp_one]
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, Q.cs.wordProd_cons]
      change _ = sref (grp Q g (simpleRoot i)) * _
      rw [sref_root]
      apply LinearMap.ext
      intro x
      change _ = grp Q _ (grp Q _ x)
      rw [← grp_mul]
      congr 2
      group
  refine ⟨l.map fun i => grp Q g (simpleRoot i), ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    refine ⟨i, ?_, rfl⟩
    have h4 : bf Q (simpleRoot i) (eL Q I1) = 0 := (hl i hi).2
    rw [eL_pair'] at h4
    by_contra h5
    have h6 : i ∉ I1 := h5
    rw [if_neg h6] at h4
    norm_num at h4
  · rw [← key, hw]
    congr 1
    group

/-- Components in the two languages. -/
theorem comp_iff (Q : CoxFactor) (Z C : Set (Space Q)) : IsComp (id : Space Q → Space Q) Z C ↔ IsCompS Q Z C := by
  have sym : ∀ S : Set (Space Q), ∀ x y, AdjIn (id : Space Q → Space Q) S x y → AdjIn (id : Space Q → Space Q) S y x :=
    fun S x y h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have syms : ∀ S : Set (Space Q), ∀ x y, Relation.ReflTransGen (AdjIn (id : Space Q → Space Q) S) x y →
      Relation.ReflTransGen (AdjIn (id : Space Q → Space Q) S) y x := by
    intro S x y h
    induction h with
    | refl => exact .refl
    | tail _ h2 ih => exact .head (sym S _ _ h2) ih
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨fun x hx => hx.1, ⟨i, hi, .refl⟩, fun x hx y hy hj => ⟨hy, hx.2.tail ⟨hx.1, hy, hj⟩⟩, fun D hD hne hcl => ?_⟩
    obtain ⟨x, hx⟩ := hne
    refine Set.Subset.antisymm hD fun y hy => ?_
    have hxy : Relation.ReflTransGen (AdjIn (id : Space Q → Space Q) Z) x y := (syms Z _ _ (hD hx).2).trans hy.2
    clear hy
    induction hxy with
    | refl => exact hx
    | tail _ h2 ih => exact hcl _ ih _ ⟨h2.2.1, (hD ih).2.tail h2⟩ h2.2.2
  · rintro ⟨h1, ⟨i, hi⟩, h3, h4⟩
    refine ⟨i, h1 hi, ?_⟩
    have h5 := h4 {j | j ∈ C ∧ Relation.ReflTransGen (AdjIn (id : Space Q → Space Q) Z) i j} (fun x hx => hx.1) ⟨i, hi, .refl⟩
      (fun x hx y hy hj => ⟨hy, hx.2.tail ⟨h1 hx.1, h1 hy, hj⟩⟩)
    refine Set.Subset.antisymm (fun y hy => ?_) ?_
    · rw [← h5] at hy
      exact ⟨h1 hy.1, hy.2⟩
    · rintro y ⟨hy, hp⟩
      clear hy
      induction hp with
      | refl => exact hi
      | tail _ h2 ih => exact h3 _ ih _ h2.2.1 h2.2.2

theorem ker_one (Q : CoxFactor) (u : Q.G) (x : Space Q) :
    x ∈ fixedWithin (α Q) (frameDiagram Q).D (grp Q u) ↔ grp Q u x = x := by
  have hs : parSpan (α Q) (frameDiagram Q).D = ⊤ := span_all Q
  unfold fixedWithin
  rw [hs, top_inf_eq, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

theorem ker_neg (Q : CoxFactor) (u : Q.G) (x : Space Q) :
    x ∈ fixedWithin (α Q) (frameDiagram Q).D (-grp Q u) ↔ grp Q u x = -x := by
  have hs : parSpan (α Q) (frameDiagram Q).D = ⊤ := span_all Q
  unfold fixedWithin
  rw [hs, top_inf_eq, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  change -(grp Q u x) = x ↔ _
  rw [neg_eq_iff_eq_neg]

theorem roots_eq (Q : CoxFactor) (u : Q.G) :
    correctionRoots (α Q) (frameDiagram Q).D (grp Q u) = PS Q 1 (RP Q {x | grp Q u x = x ∨ grp Q u x = -x}) := by
  ext a
  have h1 : IsPosRootIn (α Q) (frameDiagram Q).D a ↔ IsPosRoot Q a := by
    have h := posRoot_iff Q (frameDiagram Q).D a
    rw [h]
    exact and_iff_left fun i hi => absurd (Finset.mem_univ i) hi
  constructor
  · rintro ⟨hp, hz⟩
    have hp' := h1.1 hp
    refine ⟨⟨hp'.1, ?_⟩, by rw [inv_one, grp_one]; exact hp'⟩
    rintro x (hx | hx)
    · exact hz x (Submodule.mem_sup_left ((ker_one Q u x).2 hx))
    · exact hz x (Submodule.mem_sup_right ((ker_neg Q u x).2 hx))
  · rintro ⟨⟨hr, hx⟩, hp⟩
    rw [inv_one, grp_one] at hp
    refine ⟨h1.2 hp, fun z hz => ?_⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 hz
    rw [inner_add_right]
    have e1 : bf Q a y = 0 := hx y (Or.inl ((ker_one Q u y).1 hy))
    have e2 : bf Q a y' = 0 := hx y' (Or.inr ((ker_neg Q u y').1 hy'))
    change bf Q a y + bf Q a y' = 0
    rw [e1, e2, add_zero]

theorem rays_eq (Q : CoxFactor) (u : Q.G) :
    simpleRays (correctionRoots (α Q) (frameDiagram Q).D (grp Q u)) =
      Smp Q (PS Q 1 (RP Q {x | grp Q u x = x ∨ grp Q u x = -x})) := by
  rw [roots_eq]
  rfl

theorem br_iff (Q : CoxFactor) (i : Q.B) : Br Q i ↔ (neighborsIn (α Q) (frameDiagram Q).D i).card = 3 := by
  unfold Br
  rw [nbr_card]

/-- A node set that is joined in `A` to three nodes is a branch node of the whole diagram. -/
theorem br_of_le (Q : CoxFactor) (i : Q.B) (h : 3 ≤ {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard) : Br Q i :=
  le_antisymm ((partT Q).2.1 i) h

theorem f_inj (Q : CoxFactor) (g : Q.G) : Function.Injective fun i => (grp Q g (simpleRoot i) : Space Q) := by
  intro i j h
  have h1 := congrArg (grp Q g⁻¹) h
  simp only [grp_inv] at h1
  exact (Finsupp.single_left_injective one_ne_zero) h1

theorem arm_path (Q : CoxFactor) (g : Q.G) (A : Finset (Space Q)) (C : Set (Space Q)) (b : Space Q)
    (hC : ∀ c ∈ C, ∃ i, grp Q g (simpleRoot i) = c) (hAC : ∀ a ∈ A, a ∈ C) (hbC : b ∈ C) (hbA : b ∉ A)
    (hb : {y | y ∈ C ∧ Jn Q b y}.ncard = 3) (hconn : Connected (id : Space Q → Space Q) (A : Set (Space Q))) :
    IsPathDiagram (id : Space Q → Space Q) A := by
  classical
  let f : Q.B → Space Q := fun i => grp Q g (simpleRoot i)
  have fi : Function.Injective f := f_inj Q g
  have fad : ∀ i j, (diagram (id : Space Q → Space Q)).Adj (f i) (f j) ↔ (diagram (α Q)).Adj i j := by
    intro i j
    change (f i ≠ f j ∧ bf Q (f i) (f j) ≠ 0) ↔ (i ≠ j ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0)
    rw [fi.ne_iff]
    change (i ≠ j ∧ bf Q (grp Q g (simpleRoot i)) (grp Q g (simpleRoot j)) ≠ 0) ↔ _
    rw [bf_grp]
  let I2 : Finset Q.B := Finset.univ.filter fun i => f i ∈ A
  have mem2 : ∀ i, i ∈ I2 ↔ f i ∈ A := fun i => by simp [I2]
  have im : I2.image f = A := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem2 i).1 hi
    · intro ha
      obtain ⟨i, hi⟩ := hC a (hAC a ha)
      have hi : f i = a := hi
      exact ⟨i, (mem2 i).2 (hi ▸ ha), hi⟩
  have back : ∀ x y, Relation.ReflTransGen (AdjIn (id : Space Q → Space Q) (A : Set (Space Q))) x y → ∀ i, f i = x →
      ∃ j, f j = y ∧ Relation.ReflTransGen (AdjIn (α Q) (I2 : Set Q.B)) i j := by
    intro x y h
    induction h with
    | refl => exact fun i hi => ⟨i, hi, .refl⟩
    | @tail y z _ h2 ih =>
      intro i hi
      obtain ⟨j, hj, hp⟩ := ih i hi
      obtain ⟨k, hk⟩ := hC z (hAC z h2.2.1)
      have hk : f k = z := hk
      refine ⟨k, hk, hp.tail ⟨(mem2 j).2 (hj ▸ h2.1), (mem2 k).2 (hk ▸ h2.2.1), ?_⟩⟩
      rw [← fad, hj, hk]
      exact h2.2.2
  have conn : Connected (α Q) (I2 : Set Q.B) := by
    refine ⟨?_, fun i hi j hj => ?_⟩
    · obtain ⟨a, ha⟩ := hconn.1
      rw [← im] at ha
      obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      exact ⟨i, hi⟩
    · obtain ⟨k, hk, hp⟩ := back _ _ (hconn.2 (f i) ((mem2 i).1 hi) (f j) ((mem2 j).1 hj)) i rfl
      exact fi hk ▸ hp
  let F0 := frameDiagram Q
  let G : DiagramData (α Q) :=
    { D := I2, J := F0.J ∩ I2, K := F0.K ∩ I2, independent := F0.independent, unit := F0.unit, angle := F0.angle
      connected := conn
      colours := by
        obtain ⟨h1, h2, h3, h4⟩ := F0.colours
        refine ⟨?_, h2.mono Finset.inter_subset_left Finset.inter_subset_left,
          fun i hi j hj => h3 i (Finset.mem_inter.1 hi).1 j (Finset.mem_inter.1 hj).1,
          fun i hi j hj => h4 i (Finset.mem_inter.1 hi).1 j (Finset.mem_inter.1 hj).1⟩
        rw [← Finset.union_inter_distrib_right, h1]
        exact Finset.univ_inter I2 }
  obtain ⟨t1, t2, t3⟩ := finite_diagram_tree G
  rcases tree_path_or_triod I2 conn t1 t2 t3 with hp | ⟨b', -, hb', -⟩
  · rw [← im]
    convert path_image hp f fi.injOn fun i _ j _ => fad i j
  · exfalso
    have hm : b' ∈ branchNodes (α Q) I2 := by rw [hb']; exact Finset.mem_singleton_self _
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hm
    have B1 : Br Q b' := by
      apply br_of_le
      rw [← hb2, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro j hj
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      exact ⟨this.1.symm, this.2⟩
    obtain ⟨i, hi⟩ := hC b hbC
    have hi : f i = b := hi
    have B2 : Br Q i := by
      apply br_of_le
      rw [← hb]
      have sub : {y | y ∈ C ∧ Jn Q b y} ⊆ f '' {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0} := by
        rintro y ⟨hy, hj⟩
        obtain ⟨j, hj'⟩ := hC y hy
        have hj' : f j = y := hj'
        have ad : (diagram (id : Space Q → Space Q)).Adj (f i) (f j) := by rw [hi, hj']; exact hj
        have ad' := (fad i j).1 ad
        exact ⟨j, ⟨ad'.1.symm, ad'.2⟩, hj'⟩
      exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have e := (partT Q).2.2.1 b' i B1 B2
    apply hbA
    rw [← hi, ← e]
    exact (mem2 b').1 hb1

theorem test_iff (hA : DSYS.DSYS_A) (Q : CoxFactor) (u : Q.G) :
    hasCorrectionBranch (correctionRoots (α Q) (frameDiagram Q).D (grp Q u)) (grp Q u) ↔
      ∃ C b, OddAt Q (Smp Q (PS Q 1 (RP Q {x | grp Q u x = x ∨ grp Q u x = -x}))) C u b := by
  classical
  obtain ⟨g, I0, hg, -⟩ := hA Q {x | grp Q u x = x ∨ grp Q u x = -x} 1
  unfold hasCorrectionBranch
  rw [rays_eq]
  set Z := Smp Q (PS Q 1 (RP Q {x | grp Q u x = x ∨ grp Q u x = -x})) with hZ
  have Zr : ∀ c ∈ Z, c ∈ roots Q.cs := fun c hc => hc.1.1.1
  have Zf : Z.Finite := by rw [hg]; exact (Finset.finite_toSet I0).image _
  have nb : ∀ (C : Finset (Space Q)) (b : Space Q), {y | y ∈ (C : Set (Space Q)) ∧ Jn Q b y}.ncard =
      (C.filter fun j => (diagram (id : Space Q → Space Q)).Adj b j).card := by
    intro C b
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    rw [Finset.mem_coe, Finset.mem_filter]
    rfl
  constructor
  · rintro ⟨C, b, hc, hb, harm, w, hw, hwz⟩
    have hc' := (comp_iff Q Z _).1 hc
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    obtain ⟨v, hv, hf⟩ := inW_to Q (C : Set (Space Q)) (fun c h => Zr c (hc'.1 h)) hw
    refine ⟨(C : Set (Space Q)), b, ⟨hc', hb1, ?_, fun D hD => ?_⟩, v, hf, fun c h => ?_⟩
    · rw [nb, ← hb2]
    · have Df : D.Finite := (Finset.finite_toSet C).subset fun x hx => (hD.1 hx).1
      have h := harm Df.toFinset (by
        rw [Df.coe_toFinset, @Finset.coe_erase _ (fun a b => Classical.propDecidable (a = b)) b C]
        exact (comp_iff Q _ _).2 hD)
      rw [Set.ncard_eq_toFinset_card D Df]
      exact h.2
    · rw [← hv]
      exact hwz c (Submodule.subset_span h)
  · rintro ⟨C, b, ⟨hc, hbC, h3, hodd⟩, v, hf, hv⟩
    have Cf : C.Finite := Zf.subset hc.1
    have hCi : ∀ c ∈ C, ∃ i, grp Q g (simpleRoot i) = c := by
      intro c h
      have := hc.1 h
      rw [hg] at this
      obtain ⟨i, -, hi⟩ := this
      exact ⟨i, hi⟩
    refine ⟨Cf.toFinset, b, ?_, ?_, fun A hA' => ?_, grp Q v, ?_, fun z hz => ?_⟩
    · rw [Cf.coe_toFinset]
      exact (comp_iff Q Z C).2 hc
    · refine Finset.mem_filter.2 ⟨Cf.mem_toFinset.2 hbC, ?_⟩
      rw [← h3]
      have := nb Cf.toFinset b
      rw [Cf.coe_toFinset] at this
      rw [this]
    · have hA2 : IsCompS Q (C \ {b}) (A : Set (Space Q)) := by
        have := (comp_iff Q _ _).1 hA'
        rwa [@Finset.coe_erase _ (fun a b => Classical.propDecidable (a = b)) b Cf.toFinset, Cf.coe_toFinset] at this
      refine ⟨arm_path Q g A C b hCi (fun a ha => (hA2.1 ha).1) hbC (fun h => (hA2.1 h).2 rfl) h3 (comp_connected hA'), ?_⟩
      have := hodd _ hA2
      rwa [Set.ncard_coe_finset] at this
    · rw [Cf.coe_toFinset]
      let I1 : Finset Q.B := Finset.univ.filter fun i => (grp Q g (simpleRoot i) : Space Q) ∈ C
      have hI : (fun i => (grp Q g (simpleRoot i) : Space Q)) '' (↑I1 : Set Q.B) = C := by
        ext c
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
        · intro h
          obtain ⟨i, hi⟩ := hCi c h
          exact ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [hi]; exact h⟩), hi⟩
      rw [← hI]
      refine to_inW Q g v I1 fun x hx => hf x fun c h => ?_
      rw [← hI] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact hx i hi
    · rw [Cf.coe_toFinset] at hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact hv x hx
      | zero => rw [map_zero, map_zero]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, map_smul, hx]

theorem fix_one (Q : CoxFactor) (u : Q.G) : fixDim (α Q) (frameDiagram Q).D (grp Q u) =
    (Module.finrank ℝ (LinearMap.ker (grp Q u - LinearMap.id)) : ℤ) := by
  have h : fixedWithin (α Q) (frameDiagram Q).D (grp Q u) = LinearMap.ker (grp Q u - LinearMap.id) := by
    ext x
    rw [ker_one, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  unfold fixDim
  rw [h]

theorem fix_neg (Q : CoxFactor) (u : Q.G) : fixDim (α Q) (frameDiagram Q).D (-grp Q u) =
    (Module.finrank ℝ (LinearMap.ker (grp Q u + LinearMap.id)) : ℤ) := by
  have h : fixedWithin (α Q) (frameDiagram Q).D (-grp Q u) = LinearMap.ker (grp Q u + LinearMap.id) := by
    ext x
    rw [ker_neg, LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg]
    rfl
  unfold fixDim
  rw [h]

theorem branch_iff (Q : CoxFactor) (F : Refl) :
    (col Q F ∩ branchNodes (α Q) (frameDiagram Q).D).Nonempty ↔ ∃ b, Br Q b ∧ InJ Q F b := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hb
    exact ⟨b, (br_iff Q b).2 (Finset.mem_filter.1 h2).2, (mem_col Q F b).1 h1⟩
  · rintro ⟨b, h1, h2⟩
    exact ⟨b, Finset.mem_inter.2 ⟨(mem_col Q F b).2 h2, Finset.mem_filter.2 ⟨Finset.mem_univ b, (br_iff Q b).1 h1⟩⟩⟩

theorem law (hA : DSYS.DSYS_A) (Q : CoxFactor) (F F' : Refl) (G : DiagramData (α Q))
    (hD : G.D = (frameDiagram Q).D) (hJ : G.J = col Q F) (hK : G.K = col Q F') (L : Finset Q.B) (u : Q.G) (hn : IsNF Q L u 1) :
    2 * (rhoL Q F L u : ℤ) =
      (Module.finrank ℝ (LinearMap.ker (grp Q u - LinearMap.id)) : ℤ) +
      (Module.finrank ℝ (LinearMap.ker (grp Q u + LinearMap.id)) : ℤ) + ((col Q F).card : ℤ) - ((col Q F').card : ℤ) -
      (open Classical in if ∃ C b, OddAt Q (Smp Q (PS Q 1 (RP Q {x | grp Q u x = x ∨ grp Q u x = -x}))) C u b then
        (if ∃ b, Br Q b ∧ InJ Q F b then -2 else 2) else 0) := by
  classical
  have hw : InW (α Q) (G.D : Set Q.B) (grp Q u) := by
    rw [hD]
    exact (inW_iff Q _ _).2 ⟨u, by
      change u ∈ parabolic Q.cs ↑(Finset.univ : Finset Q.B)
      rw [Finset.coe_univ, F16.Glue.parabolic_univ]
      exact Subgroup.mem_top _, rfl⟩
  have h := branchLaw (Space Q) Q.B (α Q) G (grp Q u) hw (rhoL Q F L u)
    ⟨L, grp Q u, by rw [hD]; exact normal Q L u hn, by rw [hJ]; exact rvalue Q F L u hn.2.1⟩
  rw [correction_as_test, hD, hJ, hK, fix_one, fix_neg] at h
  rw [h]
  congr 1
  simp only [test_iff hA Q u, branch_iff]

theorem partB (hA : DSYS.DSYS_A) : DKIT.DKIT_B := by
  classical
  intro Q F L u hn
  have hcol : ∀ F : Refl, (Finset.univ.filter fun j => InJ Q F j) = col Q F := by
    intro F
    ext j
    rw [mem_col, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ j)
  cases F with
  | S =>
    have hF : ∀ j, InJ Q .SR j ↔ ¬ InJ Q .S j := by intro j; simp [InJ]
    have h := law hA Q .S .SR (frameDiagram Q) rfl rfl rfl L u hn
    have e : (Finset.univ.filter fun j => ¬ InJ Q .S j) = col Q .SR := by
      rw [← hcol]
      ext j
      rw [Finset.mem_filter, Finset.mem_filter, hF]
    rw [hcol, e]
    convert h
  | SR =>
    have hF : ∀ j, InJ Q .S j ↔ ¬ InJ Q .SR j := by intro j; simp [InJ]
    have h := law hA Q .SR .S (swapDiagram (frameDiagram Q)) rfl rfl rfl L u hn
    have e : (Finset.univ.filter fun j => ¬ InJ Q .SR j) = col Q .S := by
      rw [← hcol]
      ext j
      rw [Finset.mem_filter, Finset.mem_filter, hF]
    rw [hcol, e]
    convert h

end HXDKITAux

theorem DKIT.unitProof_DKIT : DKIT.UNIT_DKIT := by
  exact fun hA => ⟨HXDKITAux.partT, HXDKITAux.partC, HXDKITAux.partB hA⟩

namespace HXDSYSAux

open F1 F16 F18 HXRF DIMC

open F16.Glue

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

private abbrev V := Q.B →₀ ℝ

private noncomputable abbrev base (w : Q.G) (i : Q.B) : V Q :=
  grp Q w⁻¹ (simpleRoot i)

private theorem act_mul (v w : Q.G) (x : V Q) :
    grp Q (v*w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

private theorem undo (w : Q.G) (x : V Q) : grp Q w⁻¹ (grp Q w x) = x :=
  geometricRepresentation_inv_apply_apply Q.cs w x

private theorem pair_inv (w : Q.G) (x y : V Q) :
    bf Q (grp Q w⁻¹ x) y = bf Q x (grp Q w y) :=
  LD3AAux.pair_inv Q w x y

private theorem root_act (w : Q.G) {r : V Q} (hr : r ∈ roots Q.cs) :
    grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr

private theorem orth_span {r : V Q} {X : Set (V Q)} (h : ∀ x ∈ X, bf Q r x = 0)
    {v : V Q} (hv : v ∈ Submodule.span ℝ X) : bf Q r v = 0 :=
  ((Submodule.span_le (p := LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r))).2
    (fun x hx => h x hx)) hv

private theorem fixed_span {w : Q.G} {X : Set (V Q)} (h : ∀ x ∈ X, grp Q w x = x)
    {v : V Q} (hv : v ∈ Submodule.span ℝ X) : grp Q w v = v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, ha]

private structure ChamberData (P : Set (V Q)) (w : Q.G) (I : Finset Q.B) : Prop where
  simple_mem : ∀ i ∈ I, base Q w i ∈ P
  positive : ∀ r ∈ P, IsPosRoot Q (grp Q w r)
  support : ∀ r ∈ P, ∀ i ∉ I, grp Q w r i = 0

private theorem exists_chamber (X : Set (V Q)) (y : Q.G) :
    ∃ (w : Q.G) (I : Finset Q.B), ChamberData Q (PS Q y (RP Q X)) w I ∧
      ∀ t : Q.G, (∀ x ∈ X, grp Q t x = x) → w*t*w⁻¹ ∈ parabolic Q.cs (I : Set Q.B) := by
  classical
  obtain ⟨l, hl, hgen⟩ := LD3AAux.generic_perp Q (Submodule.span ℝ X)
  obtain ⟨d, hd, hpos⟩ := LD3AAux.orient_stabilizer Q (grp Q y⁻¹ l)
  let w := d*y⁻¹
  let I := Finset.univ.filter (fun i : Q.B => bf Q (simpleRoot i) (grp Q w l) = 0)
  have hw (v : V Q) : grp Q w v = grp Q d (grp Q y⁻¹ v) := act_mul Q _ _ _
  have hI (i : Q.B) : i ∈ I ↔ bf Q (simpleRoot i) (grp Q w l) = 0 := by simp [I]
  have hbase (i : Q.B) : base Q w i = grp Q y (base Q d i) := by
    simp only [base, w, mul_inv_rev, inv_inv, act_mul]
  have ho {r : V Q} (hr : r ∈ RP Q X) : bf Q (grp Q y⁻¹ r) (grp Q y⁻¹ l) = 0 := by
    exact (geometricForm_geometricRepresentation Q.cs y⁻¹ r l).trans (orth_span Q hr.2 hl)
  refine ⟨w, I, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hz := (hI i).1 hi
    have hr : base Q w i ∈ roots Q.cs := ⟨w⁻¹,i,rfl⟩
    have hp := hpos i (by rwa [← hw])
    refine ⟨⟨hr, fun x hx => hgen _ hr ((pair_inv Q w _ l).trans hz) _ (Submodule.subset_span hx)⟩, ?_⟩
    rwa [hbase, undo]
  · intro r hr
    rw [hw]
    exact LD3AAux.oriented_positive Q hd hpos hr.2 (ho hr.1)
  · intro r hr i hi
    contrapose! hi
    apply (hI _).2
    rw [hw] at hi ⊢
    exact LD3AAux.layer_support Q hd hr.2.1 (ho hr.1) i hi
  · intro t ht
    have hd' : ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q w l) := by
      intro i
      rw [hw]
      exact hd i
    have he : grp Q (w*t*w⁻¹) (grp Q w l) = grp Q w l := by
      rw [act_mul, undo, act_mul, fixed_span Q ht hl]
    have hset : (I : Set Q.B) = {i | bf Q (simpleRoot i) (grp Q w l) = 0} := Set.ext hI
    rw [hset]
    exact (F73.Bridge.fix_iff_mem_parabolic Q.cs hd' _).1 he

private theorem expand_in {P : Set (V Q)} {w : Q.G} {I : Finset Q.B}
    (H : ChamberData Q P w I) {r : V Q} (hr : r ∈ P) :
    r = ∑ i ∈ I, grp Q w r i • base Q w i := by
  classical
  calc
    r = ∑ i, grp Q w r i • base Q w i := LD3AAux.expand_frame Q w r
    _ = _ := (Finset.sum_subset (Finset.subset_univ I)
      (fun i _ hi => by rw [H.support r hr i hi, zero_smul])).symm

private theorem cone_sum {T : Set (V Q)} (I : Finset Q.B) (c : Q.B → ℝ)
    (v : Q.B → V Q) (hc : ∀ i ∈ I, 0 ≤ c i) (hv : ∀ i ∈ I, v i ∈ T) :
    ∑ i ∈ I, c i • v i ∈ Submodule.span NNReal T := by
  apply Submodule.sum_mem
  intro i hi
  exact (Submodule.span NNReal T).smul_mem (⟨c i, hc i hi⟩ : NNReal)
    (Submodule.subset_span (hv i hi))

private theorem simple_extreme {P : Set (V Q)} {w : Q.G} {I : Finset Q.B}
    (H : ChamberData Q P w I) (i : Q.B) (hi : i ∈ I) :
    base Q w i ∈ Smp Q P := by
  classical
  refine ⟨H.simple_mem i hi, ?_⟩
  intro hc
  let L : V Q →ₗ[ℝ] ℝ := (∑ j ∈ Finset.univ.erase i, Finsupp.lapply (R := ℝ) j).comp (grp Q w)
  have eval (v : V Q) : L v = ∑ j ∈ Finset.univ.erase i, grp Q w v j := by
    simp [L, LinearMap.sum_apply]
  have sep (r : V Q) (hr : r ∈ P \ {base Q w i}) : 0 < L r := by
    have hp := H.positive r hr.1
    rw [eval]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hp.2 j) ?_
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ.erase i) => hp.2 j)).1 he.symm
    have heq := F73.RootApi.eq_simpleRoot_of_support Q.cs hp i
      (fun j hj => hz _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
    apply hr.2
    exact (undo Q w r).symm.trans (congrArg (grp Q w⁻¹) heq)
  have claim {v : V Q} (hv : v ∈ Submodule.span NNReal (P \ {base Q w i})) : v = 0 ∨ 0 < L v := by
    induction hv using Submodule.span_induction with
    | mem x hx => exact Or.inr (sep x hx)
    | zero => exact Or.inl rfl
    | add x z _ _ hx hz =>
      rcases hx with rfl | hx
      · simpa using hz
      rcases hz with rfl | hz
      · right
        simpa using hx
      exact Or.inr (by rw [map_add]; positivity)
    | smul c x _ hx =>
      rcases eq_or_ne c 0 with rfl | h
      · simp
      rcases hx with rfl | hx
      · simp
      right
      change 0 < L ((c : ℝ) • x)
      rw [map_smul, smul_eq_mul]
      exact mul_pos (by exact_mod_cast (pos_iff_ne_zero.mpr h)) hx
  rcases claim hc with h | h
  · exact root_ne_zero' Q (show base Q w i ∈ roots Q.cs from ⟨_,i,rfl⟩) h
  · have hz : L (base Q w i) = 0 := by
      rw [eval]
      apply Finset.sum_eq_zero
      intro j hj
      simp [base,grp_inv_apply,simpleRoot,(Finset.ne_of_mem_erase hj).symm]
    exact h.ne' hz

private theorem simples_in {P : Set (V Q)} {w : Q.G} {I : Finset Q.B}
    (H : ChamberData Q P w I) :
    Smp Q P = base Q w '' (I : Set Q.B) := by
  classical
  ext r
  constructor
  · intro hr
    by_contra hn
    apply hr.2
    have hm := cone_sum Q (T := P \ {r}) I (fun i => grp Q w r i) (base Q w)
      (fun i _ => (H.positive _ hr.1).2 i) (by
        intro i hi
        refine ⟨H.simple_mem i hi, ?_⟩
        intro h
        exact hn ⟨i, hi, h⟩)
    rwa [← expand_in Q H hr.1] at hm
  · rintro ⟨i, hi, rfl⟩
    exact simple_extreme Q H i hi

theorem simple_system : DSYS.DSYS_A := by
  intro Q X y
  obtain ⟨w,I,H,_⟩ := exists_chamber Q X y
  exact ⟨w⁻¹,I,simples_in Q H, fun r hr => ⟨_, (H.positive r hr).2, expand_in Q H hr⟩⟩

private theorem pair_expand {P : Set (V Q)} {w : Q.G} {I : Finset Q.B}
    (H : ChamberData Q P w I) {r : V Q} (hr : r ∈ P) (v : V Q) :
    bf Q r v = ∑ i ∈ I, grp Q w r i * bf Q (base Q w i) v := by
  conv_lhs => rw [expand_in Q H hr]
  simp [bf, map_sum, LinearMap.sum_apply, LinearMap.smul_apply]

theorem simple_face : DSYS.DSYS_B := by
  classical
  intro Q X y v h
  obtain ⟨w,I,H,_⟩ := exists_chamber Q X y
  let J := I.filter fun i => bf Q (base Q w i) v = 0
  have face (r : V Q) : r ∈ PS Q y (RP Q (insert v X)) ↔
      r ∈ PS Q y (RP Q X) ∧ bf Q r v = 0 := by simp [PS, RP, and_assoc, and_left_comm, and_comm]
  have hj := simples_in Q H
  have hD (i : Q.B) (hi : i ∈ I) : 0 ≤ bf Q (base Q w i) v :=
    h _ (simple_extreme Q H i hi)
  have H' : ChamberData Q (PS Q y (RP Q (insert v X))) w J := by
    constructor
    · intro i hi
      obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
      exact (face _).2 ⟨H.simple_mem i hi,hz⟩
    · intro r hr
      exact H.positive r ((face _).1 hr).1
    · intro r hr i hi
      obtain ⟨hp,hz⟩ := (face _).1 hr
      by_cases hI : i ∈ I
      · rw [pair_expand Q H hp v] at hz
        have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg
          ((H.positive _ hp).2 j) (hD j hj))).1 hz i hI
        exact (mul_eq_zero.mp ht).resolve_right (fun e => hi (Finset.mem_filter.mpr ⟨hI,e⟩))
      · exact H.support r hp i hI
  rw [simples_in Q H', hj]
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i,hi,rfl⟩,hz⟩
  · rintro ⟨⟨i,hi,rfl⟩,hz⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hz⟩,rfl⟩

private theorem neg_rp {X : Set (V Q)} {r : V Q} (hr : r ∈ RP Q X) : -r ∈ RP Q X := by
  exact ⟨(neg_mem_roots_iff _ _).2 hr.1, fun x hx => by simp [bf,
    show F16.CoxeterMatrix.geometricForm Q.M r x = 0 from hr.2 x hx]⟩

private theorem ps_sign (X : Set (V Q)) (y : Q.G) {r : V Q} (hr : r ∈ RP Q X) :
    r ∈ PS Q y (RP Q X) ∨ -r ∈ PS Q y (RP Q X) := by
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs (root_act Q y⁻¹ hr.1) with hp | hn
  · exact Or.inl ⟨hr,hp⟩
  · right
    exact ⟨neg_rp Q hr, by rwa [map_neg]⟩

theorem dual_vectors : DSYS.DSYS_D := by
  classical
  intro Q X y
  obtain ⟨w,I,H,_⟩ := exists_chamber Q X y
  let U := Submodule.span ℝ (RP Q X)
  let B := F16.CoxeterMatrix.geometricForm Q.M
  have pair_comm (x z : V Q) : bf Q x z = bf Q z x := LD3AAux.U09b2Aux.pair_comm Q x z
  constructor
  · intro c
    obtain ⟨ω,hω⟩ := F73.Bridge.exists_fundamentalWeights Q.cs
    let z : V Q := grp Q w⁻¹ (∑ i, c (base Q w i) • ω i)
    have hz (i : Q.B) : bf Q (base Q w i) z = c (base Q w i) := by
      change bf Q (grp Q w⁻¹ _) (grp Q w⁻¹ _) = _
      rw [show ∀ a b, bf Q (grp Q w⁻¹ a) (grp Q w⁻¹ b) = bf Q a b from
        geometricForm_geometricRepresentation Q.cs w⁻¹]
      simp [bf, map_sum, hω]
    have hdis : Disjoint U (B.orthogonal U) := by
      apply disjoint_iff_inf_le.mpr
      intro x hx
      change x = 0
      by_contra hne
      exact (geometricForm_pos Q.cs x hne).ne' (hx.2 x hx.1)
    have htop := ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
      (B := B) F73.RootApi.geometricForm_isRefl).2 hdis).sup_eq_top
    obtain ⟨u,hu,t,ht,he⟩ := Submodule.mem_sup.mp (show z ∈ U ⊔ B.orthogonal U by rw [htop]; trivial)
    refine ⟨u,hu,?_⟩
    intro a ha
    rw [simples_in Q H] at ha
    obtain ⟨i,hi,rfl⟩ := ha
    have ht' : bf Q (base Q w i) t = 0 := ht _ (Submodule.subset_span (H.simple_mem i hi).1)
    have := hz i
    rw [← he] at this
    change B (base Q w i) (u+t) = _ at this
    rw [map_add, show B (base Q w i) t = 0 from ht', add_zero] at this
    exact this
  · intro u hu huD
    have hpos (r : V Q) (hr : r ∈ PS Q y (RP Q X)) : bf Q r u = 0 := by
      rw [pair_expand Q H hr]
      apply Finset.sum_eq_zero
      intro i hi
      rw [huD _ (simple_extreme Q H i hi),mul_zero]
    have huR (r : V Q) (hr : r ∈ RP Q X) : bf Q u r = 0 := by
      rw [pair_comm]
      rcases ps_sign Q X y hr with hp | hn
      · exact hpos r hp
      · simpa [bf, LinearMap.map_neg₂] using hpos _ hn
    by_contra hne
    exact (geometricForm_pos Q.cs u hne).ne' (orth_span Q huR hu)

theorem chamber_unique : DSYS.DSYS_E := by
  classical
  intro Q X y g hg
  obtain ⟨w,I,H,hfix⟩ := exists_chamber Q X y
  let Dom (v : V Q) := ∀ a ∈ Smp Q (PS Q y (RP Q X)), 0 ≤ bf Q a v
  have transfer {v : V Q} (hd : Dom v) :
      grp Q w v ∈ F25.closedChamberOn Q.M (I : Set Q.B) := by
    intro i hi
    change 0 ≤ bf Q (simpleRoot i) (grp Q w v)
    rw [← pair_inv]
    exact hd _ (simple_extreme Q H _ hi)
  have unique (t : Q.G) (ht : ∀ x ∈ X, grp Q t x = x) (v : V Q) (h1 : Dom v)
      (h2 : Dom (grp Q t v)) : grp Q t v = v := by
    have he : grp Q (w*t*w⁻¹) (grp Q w v) = grp Q w (grp Q t v) := by rw [act_mul, undo, act_mul]
    have horbit : grp Q (w*t*w⁻¹) (grp Q w v) ∈ F25.closedChamberOn Q.M (I : Set Q.B) := by
      rw [he]
      exact transfer h2
    have ea : grp Q (w*t*w⁻¹) (grp Q w v) = grp Q w v :=
      F25.pfd_unique Q.cs (transfer h1) (hfix t ht) horbit
    rw [he] at ea
    exact geometricRepresentation_apply_injective Q.cs w ea
  refine ⟨unique g hg,?_⟩
  intro hmap
  obtain ⟨ρ,hρ⟩ := F73.RootApi.exists_openChamber Q.cs
  let z := grp Q y ρ
  have hz {a : V Q} (ha : a ∈ Smp Q (PS Q y (RP Q X))) : 0 < bf Q a z := by
    change 0 < bf Q a (grp Q y ρ)
    rw [← pair_inv]
    exact (F73.RootApi.mem_positiveRoots_iff_form_pos Q.cs hρ ha.1.2.1).1 ha.1.2
  have ht (x : V Q) (hx : x ∈ X) : grp Q g⁻¹ x = x := by
    simpa [hg x hx] using undo Q g x
  have he := unique g⁻¹ ht z (fun _ ha => (hz ha).le) (by
    intro a ha
    rw [← pair_inv, inv_inv]
    exact (hz (hmap _ ha)).le)
  have hf : grp Q (y⁻¹*g⁻¹*y) ρ = ρ := by
    rw [act_mul, act_mul, show grp Q g⁻¹ (grp Q y ρ) = z from he, undo]
  have ht1 := F73.Bridge.eq_one_of_mem_openChamber Q.cs (w := y⁻¹*g⁻¹*y) hρ
    (show ∀ i, 0 < bf Q (simpleRoot i) (grp Q (y⁻¹*g⁻¹*y) ρ) by rwa [hf])
  simpa [mul_assoc] using congrArg (fun t : Q.G => y*t*y⁻¹) ht1

private abbrev Pos (X : Set (V Q)) (y : Q.G) := PS Q y (RP Q X)

private theorem opposite_excluded {X : Set (V Q)} {y : Q.G} {r : V Q}
    (h : r ∈ Pos Q X y) : -r ∉ Pos Q X y := by
  intro hn
  have hle (i : Q.B) : grp Q y⁻¹ r i ≤ 0 := by
    have hi := hn.2.2 i
    simpa only [map_neg,Finsupp.neg_apply,neg_nonneg] using hi
  exact (F73.Bridge.root_nonneg_or_nonpos Q.cs h.2.1).2 ⟨h.2.2,hle⟩

private theorem chamber_subset_eq {X : Set (V Q)} {y z : Q.G}
    (h : Pos Q X y ⊆ Pos Q X z) : Pos Q X y = Pos Q X z := by
  refine Set.Subset.antisymm h ?_
  intro r hr
  exact (ps_sign Q X y hr.1).resolve_right (fun hn => opposite_excluded Q hr (h hn))

private theorem chart_positive_iff {X : Set (V Q)} {y w : Q.G} {I : Finset Q.B}
    (H : ChamberData Q (Pos Q X y) w I) {r : V Q} (hr : r ∈ RP Q X) :
    IsPosRoot Q (grp Q w r) ↔ r ∈ Pos Q X y := by
  refine ⟨fun hp => (ps_sign Q X y hr).resolve_right ?_, H.positive r⟩
  intro hn
  have h := H.positive _ hn
  rw [map_neg] at h
  exact (F73.Bridge.root_nonneg_or_nonpos Q.cs hp.1).2 ⟨hp.2, fun i => neg_nonneg.mp (h.2 i)⟩

private theorem span_act (w : Q.G) {S T : Set (V Q)}
    (h : ∀ r ∈ S, grp Q w r ∈ T) {v : V Q} (hv : v ∈ Submodule.span NNReal S) :
    grp Q w v ∈ Submodule.span NNReal T := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    change grp Q w ((c : ℝ) • x) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private theorem simple_transport {P T : Set (V Q)} (s : Q.G)
    (hs : ∀ r : V Q, grp Q s (grp Q s r) = r)
    (hm : ∀ r, r ∈ T ↔ grp Q s r ∈ P) :
    Smp Q T = grp Q s '' Smp Q P := by
  have hm' (r : V Q) : grp Q s r ∈ T ↔ r ∈ P := by rw [hm,hs]
  have mem (r : V Q) : r ∈ Smp Q T ↔ grp Q s r ∈ Smp Q P := by
    constructor
    · intro hr
      refine ⟨(hm r).1 hr.1,fun hc => hr.2 ?_⟩
      have ht : grp Q s (grp Q s r) ∈ Submodule.span NNReal (T \ {r}) := by
        apply span_act Q s (S := P \ {grp Q s r}) _ hc
        rintro b ⟨hb,hn⟩
        refine ⟨(hm' b).2 hb,?_⟩
        intro e
        exact hn ((geometricRepresentation_apply_injective Q.cs s) (e.trans (hs _).symm))
      rwa [hs] at ht
    · intro hr
      refine ⟨(hm r).2 hr.1,fun hc => hr.2 (span_act Q s ?_ hc)⟩
      rintro b ⟨hb,hn⟩
      exact ⟨(hm b).1 hb,fun e => hn ((geometricRepresentation_apply_injective Q.cs s) e)⟩
  ext r
  constructor
  · exact fun h => ⟨_,(mem _).1 h,hs _⟩
  · rintro ⟨r,hr,rfl⟩
    exact (mem _).2 ((hs _).symm ▸ hr)

private theorem crossing_wall {X : Set (V Q)} {y z : Q.G} {S : Finset (V Q)}
    (hs : (S : Set (V Q)) = Pos Q X y \ Pos Q X z) (hne : S.Nonempty)
    {w : Q.G} {I : Finset Q.B} (H : ChamberData Q (Pos Q X y) w I) :
    ∃ i ∈ I, base Q w i ∈ S := by
  classical
  by_contra! hn
  obtain ⟨r,hr⟩ := hne
  have hh : r ∈ Pos Q X y \ Pos Q X z := hs ▸ hr
  apply hh.2
  have hb (i : Q.B) (hi : i ∈ I) : base Q w i ∈ Pos Q X z := by
    by_contra hz
    exact hn i hi (show base Q w i ∈ (S : Set _) from hs.symm ▸ ⟨H.simple_mem i hi,hz⟩)
  refine ⟨hh.1.1,root_act Q _ hh.1.1.1,?_⟩
  intro j
  have eqv := congrArg (fun v : V Q => (grp Q z⁻¹ v) j) (expand_in Q H hh.1)
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at eqv
  rw [eqv]
  exact Finset.sum_nonneg fun i hi => mul_nonneg ((H.positive _ hh.1).2 i) ((hb _ hi).2.2 j)

private theorem change_finite (X : Set (V Q)) (z : Q.G) (S : Finset (V Q)) :
    ∀ y : Q.G, (S : Set (V Q)) = Pos Q X y \ Pos Q X z →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → bf Q a b = 0) →
    (S : Set (V Q)) ⊆ Smp Q (Pos Q X y) ∧
      Smp Q (Pos Q X z) = sA Q S '' Smp Q (Pos Q X y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro y hS horth
    by_cases hne : S.Nonempty
    · obtain ⟨w,I,H,_⟩ := exists_chamber Q X y
      obtain ⟨i,hi,hdS⟩ := crossing_wall Q hS hne H
      let d := base Q w i
      let s := w⁻¹ * Q.cs.simple i * w
      have hd : d ∈ S := hdS
      have hdP := H.simple_mem i hi
      have hdR := hdP.1.1
      have hdZ : d ∉ Pos Q X z := (show d ∈ Pos Q X y \ Pos Q X z from hS ▸ hd).2
      have hndZ : -d ∈ Pos Q X z := (ps_sign Q X z hdP.1).resolve_left hdZ
      have sinv : s⁻¹ = s := by simp [s, mul_assoc, Q.cs.inv_simple]
      have ss (v : V Q) : grp Q s (grp Q s v) = v := by simpa only [sinv] using undo Q s v
      have refl (v : V Q) : grp Q s v = v - (2*bf Q d v) • d := by
        dsimp only [s, d, base, grp, bf]
        simpa only [inv_inv] using geometricRepresentation_conj_apply Q.cs w⁻¹ i v
      have sd : grp Q s d = -d := by
        rw [refl, show bf Q d d = 1 from F73.RootApi.form_root_self Q.cs hdR, mul_one,two_smul]
        abel
      have sr {r : V Q} (hr : r ∈ RP Q X) : grp Q s r ∈ RP Q X := by
        refine ⟨root_act Q _ hr.1,?_⟩
        intro x hx
        rw [refl]
        simp [bf, LinearMap.sub_apply, LinearMap.smul_apply,
          show F16.CoxeterMatrix.geometricForm Q.M r x = 0 from hr.2 _ hx,
          show F16.CoxeterMatrix.geometricForm Q.M d x = 0 from hdP.1.2 _ hx]
      have sw (r : V Q) : r ∈ Pos Q X (s*y) ↔ grp Q s r ∈ Pos Q X y := by
        have er : grp Q (s*y)⁻¹ r = grp Q y⁻¹ (grp Q s r) := by rw [mul_inv_rev, sinv, act_mul]
        change (_ ∧ IsPosRoot Q _) ↔ (_ ∧ IsPosRoot Q _)
        rw [er]
        exact and_congr_left fun _ => ⟨sr, fun h => ss r ▸ sr h⟩
      have other {r : V Q} (hr : r ∈ Pos Q X y) (hn : r ≠ d) : grp Q s r ∈ Pos Q X y := by
        apply (chart_positive_iff Q H (sr hr.1)).1
        have eq1 : grp Q w (grp Q s r) = grp Q (Q.cs.simple i) (grp Q w r) := by
          simp only [s,act_mul,grp_inv_apply]
        rw [eq1]
        apply F73.RootApi.simple_apply_mem_positiveRoots Q.cs (H.positive r hr) i
        intro e
        exact hn ((undo Q w r).symm.trans (congrArg (grp Q w⁻¹) e))
      have hmove : Smp Q (Pos Q X (s*y)) = grp Q s '' Smp Q (Pos Q X y) :=
        simple_transport Q s ss sw
      let T := S.erase d
      have hT : (T : Set (V Q)) = Pos Q X (s*y) \ Pos Q X z := by
        ext r
        constructor
        · intro hr
          obtain ⟨hn,hrS⟩ := Finset.mem_erase.mp hr
          have hp : r ∈ Pos Q X y \ Pos Q X z := hS ▸ hrS
          exact ⟨(sw _).2 (other hp.1 hn),hp.2⟩
        · rintro ⟨hr,hnz⟩
          have hsr := (sw r).1 hr
          have hnd : grp Q s r ≠ d := by
            intro he
            apply hnz
            rw [← ss r, he, sd]
            exact hndZ
          have hp : r ∈ Pos Q X y := ss r ▸ other hsr hnd
          apply Finset.mem_erase.mpr
          refine ⟨?_,show r ∈ (S : Set _) from hS.symm ▸ ⟨hp,hnz⟩⟩
          rintro rfl
          exact opposite_excluded Q hp (sd ▸ hsr)
      have hsub : T ⊂ S := Finset.erase_ssubset hd
      obtain ⟨hinc,hsys⟩ := ih T hsub (s*y) hT
        (fun a ha b hb => horth _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb))
      have sfix {b : V Q} (hb : b ∈ T) : grp Q s b = b := by
        rw [refl, horth d hd b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm]
        simp
      constructor
      · intro b hb
        by_cases e : b = d
        · rw [e]
          exact simple_extreme Q H i hi
        · have hbT : b ∈ T := Finset.mem_erase.mpr ⟨e,hb⟩
          obtain ⟨a,ha,ea⟩ := hmove ▸ hinc hbT
          have eab : a = b := (ss a).symm.trans ((congrArg (grp Q s) ea).trans (sfix hbT))
          exact eab ▸ ha
      · have comp (v : V Q) : sA Q T (grp Q s v) = sA Q S v := by
          have pair (b : V Q) (hb : b ∈ T) : bf Q b (grp Q s v) = bf Q b v := by
            rw [← pair_inv, sinv, sfix hb]
          simp only [sA,finsum_mem_coe_finset]
          have rsum : (∑ b ∈ T, (2*bf Q b (grp Q s v)) • b) =
              ∑ b ∈ T, (2*bf Q b v) • b := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [pair b hb]
          rw [rsum, refl]
          have split := Finset.add_sum_erase S (fun b => (2*bf Q b v) • b) hd
          rw [← split]
          change v - _ - ∑ b ∈ S.erase d, _ = _
          abel
        rw [hsys,hmove,Set.image_image]
        exact Set.image_congr fun v _ => comp v
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      have heq : Pos Q X y = Pos Q X z := chamber_subset_eq Q (by
        intro r hr
        by_contra hz
        have : r ∈ ((∅ : Finset (V Q)) : Set _) := hS.symm ▸ ⟨hr,hz⟩
        simp at this)
      have hid : sA Q (∅ : Set (V Q)) = id := by
        funext v
        simp [sA]
      simp [heq,hid]

theorem orthogonal_change : DSYS.DSYS_C := by
  classical
  intro Q X y z A hA horth
  have ha : A = Pos Q X y \ Pos Q X z := by
    ext r
    rw [hA]
    change (_ ∧ IsNegRoot Q _) ↔ (_ ∧ _)
    apply and_congr_right
    intro hr
    have hroot := root_act Q z⁻¹ hr.1.1
    have hs := F73.Bridge.root_nonneg_or_nonpos Q.cs hroot
    exact ⟨fun hn hp => hs.2 ⟨hp.2.2,hn.2⟩,fun h => ⟨hroot,
      hs.1.resolve_left (fun hp => h ⟨hr.1,hroot,hp⟩)⟩⟩
  have hf : A.Finite := (F73.RootApi.roots_finite Q.cs).subset
    (fun r hr => (show r ∈ Pos Q X y \ Pos Q X z from ha ▸ hr).1.1.1)
  simpa only [hf.coe_toFinset] using change_finite Q X z hf.toFinset y
    (hf.coe_toFinset.trans ha) (by simpa using horth)

end HXDSYSAux

theorem DSYS.unitProof_DSYS : DSYS.UNIT_DSYS := by
  exact ⟨HXDSYSAux.simple_system, HXDSYSAux.simple_face, HXDSYSAux.orthogonal_change,
    HXDSYSAux.dual_vectors, HXDSYSAux.chamber_unique⟩

namespace HXDEFMAux

open F1 F16 F18 HXRF DIMC RSIDE

open HXRF.U09b2Aux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl)

local notation "V" => Q.B →₀ ℝ

noncomputable def form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := by
  classical
  apply LinearMap.mk₂ ℝ (EF Q F)
  · intro x z y
    simp [EF, add_mul, mul_add, Finset.sum_add_distrib] <;> ring
  · intro c x y
    have pull (a b : ℝ) : a * (c*b) = c*(a*b) := by ring
    simp only [EF, Finsupp.smul_apply, smul_eq_mul, mul_assoc c, pull, ← Finset.mul_sum]
    ring
  · intro x y z
    simp [EF, add_mul, mul_add, Finset.sum_add_distrib] <;> ring
  · intro c x y
    have pull (a b : ℝ) : a * (c*b) = c*(a*b) := by ring
    simp only [EF, Finsupp.smul_apply, smul_eq_mul, pull, ← Finset.mul_sum]
    ring

open Classical in
lemma entry (i j : Q.B) :
    EF Q F (simpleRoot i) (simpleRoot j) =
      (if i = j then (1:ℝ)/2 else 0) +
      (if InJ Q F i ∧ ¬ InJ Q F j then bf Q (simpleRoot i) (simpleRoot j) else 0) := by
  classical
  by_cases h : i = j <;> by_cases hi : InJ Q F i <;> by_cases hj : InJ Q F j <;>
    simp_all [EF, simpleRoot, Finsupp.single_apply, mul_ite, ite_mul, Finset.sum_ite_irrel]

lemma same_colour {i j : Q.B} (h : InJ Q F i ↔ InJ Q F j) :
    Q.chi.colour i = Q.chi.colour j := by
  cases F <;> cases hi : Q.chi.colour i <;> cases hj : Q.chi.colour j <;>
    simp_all [InJ]

lemma symmetric_part :
    form Q F + (form Q F).flip = F16.CoxeterMatrix.geometricForm Q.M := by
  classical
  apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
  intro i
  apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
  intro j
  have bi : ∀ k : Q.B, (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)) k = simpleRoot k := fun _ => rfl
  rw [bi, bi]
  change EF Q F (simpleRoot i) (simpleRoot j) + EF Q F (simpleRoot j) (simpleRoot i) = bf Q (simpleRoot i) (simpleRoot j)
  rw [entry, entry]
  by_cases he : i = j
  · subst j
    have h1 : bf Q (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self i
    rw [h1]
    by_cases hi : InJ Q F i <;> simp [hi] <;> norm_num
  · have orth (hc : InJ Q F i ↔ InJ Q F j) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi he (same_colour Q F hc)
    rw [pair_comm Q (simpleRoot j) (simpleRoot i)]
    have he' : ¬ j = i := fun h => he h.symm
    by_cases hi : InJ Q F i <;> by_cases hj : InJ Q F j <;>
      simp_all

lemma symm_E (x y : V) : EF Q F x y + EF Q F y x = bf Q x y :=
  congrArg (fun f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => f x y) (symmetric_part Q F)

lemma partA : DEFM.DEFM_A := by
  intro Q F
  exact ⟨fun x z y => LinearMap.congr_fun ((form Q F).map_add x z) y,
    fun x y z => (form Q F x).map_add y z,
    fun c x y => ⟨LinearMap.congr_fun ((form Q F).map_smul c x) y, (form Q F x).map_smul c y⟩,
    symm_E Q F⟩

lemma expand_left (x y : V) : EF Q F x y = ∑ i, x i * EF Q F (simpleRoot i) y := by
  have hx : ∑ i, x i • (simpleRoot i : V) = x :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr x
  change (form Q F).flip y x = _
  conv_lhs => rw [← hx, map_sum]
  simp only [map_smul, smul_eq_mul]; rfl

lemma expand_right (x y : V) : EF Q F x y = ∑ i, y i * EF Q F x (simpleRoot i) := by
  have hy : ∑ i, y i • (simpleRoot i : V) = y :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr y
  change form Q F x y = _
  conv_lhs => rw [← hy, map_sum]
  simp only [map_smul, smul_eq_mul]; rfl

lemma jcol_eq (i : Q.B) : InJ Q F i ↔ Q.chi.colour i = HXU06.jcol F := by
  cases F <;> rfl

lemma partB : DEFM.DEFM_B := by
  classical
  intro Q F i y
  constructor
  · intro hi
    have h : EF Q F (simpleRoot i) y = y i / 2 := by
      rw [expand_right]
      simp [entry, hi, mul_ite]
      <;> ring
    refine ⟨h, ?_⟩
    have hc := k_act Q F y i
    simp only [if_neg hi, cKb] at hc
    have hs := symm_E Q F y (simpleRoot i)
    linarith
  · intro hi
    have h : EF Q F y (simpleRoot i) = y i / 2 := by
      rw [expand_left]
      simp [entry, hi, mul_ite]
      <;> ring
    refine ⟨h, ?_⟩
    have hc := colour_act Q (HXU06.jcol F) y i
    rw [if_pos ((jcol_eq Q F i).mp hi)] at hc
    have hs := symm_E Q F y (simpleRoot i)
    unfold cJ
    linarith

lemma class_twice (e : Bool) (x : V) :
    grp Q (Q.chi.prod e) (grp Q (Q.chi.prod e) x) = x := by
  rw [← group_mul, colour_invol]
  simp [grp]

lemma k_eq : HXRF.cK Q F = Q.chi.prod (!(HXU06.jcol F)) := by cases F <;> rfl

lemma partC : DEFM.DEFM_C := by
  classical
  intro Q F e x y
  by_cases he : e = HXU06.jcol F
  · subst e
    let c := grp Q (cJ Q F)
    have row (z : Q.B →₀ ℝ) (i : Q.B) : EF Q F (simpleRoot i) z =
        if InJ Q F i then -(c z) i / 2 else z i / 2 := by
      by_cases hi : InJ Q F i
      · simpa [hi,c] using ((partB Q F i z).2 hi).2
      · simpa [hi] using ((partB Q F i z).1 hi).1
    change EF Q F (c x) (c y) = EF Q F y x
    rw [expand_left, expand_left Q F y]
    apply Finset.sum_congr rfl
    intro i _
    rw [row, row]
    by_cases hi : InJ Q F i
    · simp only [hi, if_true, c, cJ, class_twice]; ring
    · have hn := mt (jcol_eq Q F i).mpr hi
      simp only [hi, if_false, c, cJ, colour_act, if_neg hn, sub_zero]; ring
  · have he' : e = !(HXU06.jcol F) := by cases e <;> cases F <;> simp_all [HXU06.jcol]
    subst e
    let c := grp Q (HXRF.cK Q F)
    have col (z : Q.B →₀ ℝ) (i : Q.B) : EF Q F z (simpleRoot i) =
        if InJ Q F i then z i / 2 else -(c z) i / 2 := by
      by_cases hi : InJ Q F i
      · simpa [hi] using ((partB Q F i z).2 hi).1
      · simpa [hi,c] using ((partB Q F i z).1 hi).2
    rw [← k_eq]
    change EF Q F (c x) (c y) = EF Q F y x
    rw [expand_right, expand_right Q F y x]
    apply Finset.sum_congr rfl
    intro i _
    rw [col, col]
    by_cases hi : InJ Q F i
    · have hc (z : Q.B →₀ ℝ) : c z i = z i := by simpa [hi, c, cKb] using k_act Q F z i
      simp only [hi, if_true, hc]; ring
    · simp only [hi, if_false, c, k_eq, class_twice]; ring

private def nextColour : Bool → ℕ → Bool
  | e, 0 => e
  | e, n+1 => nextColour (!e) n

private lemma alt_last (e : Bool) (n : ℕ) :
    alt Q e (n+1) = alt Q e n * Q.chi.prod (nextColour e n) := by
  induction n generalizing e with
  | zero => simp [alt, nextColour]
  | succ n ih => rw [alt, ih (!e)]; simp only [alt, nextColour, mul_assoc]

private noncomputable def front (e : Bool) (x y : V) : ℝ :=
  if e = HXU06.jcol F then EF Q F y x else EF Q F x y

private lemma front_step (e : Bool) (x y : V) :
    front Q F e (grp Q (Q.chi.prod e) x) (grp Q (Q.chi.prod e) y) = front Q F (!e) x y := by
  unfold front
  by_cases he : e = HXU06.jcol F
  · have hn : ¬ (!e) = HXU06.jcol F := by rw [he]; cases HXU06.jcol F <;> simp
    rw [if_pos he, if_neg hn]
    exact partC Q F e y x
  · have hn : (!e) = HXU06.jcol F := by cases e <;> cases F <;> simp_all [HXU06.jcol]
    rw [if_neg he, if_pos hn]
    exact partC Q F e x y

private lemma front_alt (e : Bool) (n : ℕ) (x y : V) :
    front Q F e (grp Q (alt Q e n) x) (grp Q (alt Q e n) y) =
      front Q F (nextColour e n) x y := by
  induction n generalizing e with
  | zero => simp [alt, nextColour, grp]
  | succ n ih => simp only [alt, nextColour, group_mul, front_step, ih]

private lemma simple_front (e : Bool) (i : Q.B) (hi : Q.chi.colour i = e) (y : V) :
    front Q F e (simpleRoot i) y = y i / 2 ∧
    front Q F e y (simpleRoot i) = -(grp Q (Q.chi.prod e) y) i / 2 := by
  by_cases he : e = HXU06.jcol F
  · have h := (partB Q F i y).2 ((jcol_eq Q F i).mpr (hi.trans he))
    simpa [front, he, cJ] using h
  · have h := (partB Q F i y).1 (fun h => he (hi.symm.trans ((jcol_eq Q F i).mp h)))
    have hd : (!(HXU06.jcol F)) = e := by clear h hi; cases e <;> cases F <;> simp_all [HXU06.jcol]
    simpa [front, he, k_eq, hd] using h

private lemma pre_positive (w : Q.G) (r : V) (hr : IsPosRoot Q r) (hn : ¬ InInv Q w r) :
    IsPosRoot Q (grp Q w⁻¹ r) := by
  have h := F16.Glue.geometricRepresentation_mem_roots Q.cs w⁻¹ hr.1
  refine ⟨h, ?_⟩
  exact (sign_root Q h).resolve_right (fun hneg => hn ⟨hr, h, hneg⟩)

private lemma other_coordinate (e : Bool) (r : V) (hr : IsPosRoot Q r) (i : Q.B)
    (hne : simpleRoot i ≠ r) : 0 ≤ grp Q (Q.chi.prod e) r i := by
  by_cases h : ∀ j, 0 ≤ grp Q (Q.chi.prod e) r j
  · exact h i
  obtain ⟨j, hj, rfl⟩ := colour_cross Q e r hr h
  have hij : j ≠ i := by rintro rfl; exact hne rfl
  rw [← hj, own_colour_neg]
  simp [simpleRoot, Finsupp.single_apply, hij]

lemma partD : DEFM.DEFM_D := by
  intro Q F s p r hs _ hr hd hp hpp hrr
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let e := !(HXU06.jcol F)
  let w := alt Q e n
  let d := nextColour e n
  let u := grp Q w⁻¹ p
  let v := grp Q w⁻¹ r
  have hu : IsPosRoot Q u := pre_positive Q w p hp.1 hpp
  have hv : IsPosRoot Q v := pre_positive Q w r hr hrr
  have hneg : IsNegRoot Q (grp Q (Q.chi.prod d) u) := by
    have hn := hp.2
    have hinv : (Q.chi.prod d)⁻¹ = Q.chi.prod d := inv_eq_of_mul_eq_one_left (colour_invol Q d)
    change IsNegRoot Q (grp Q (alt Q e (n+1))⁻¹ p) at hn
    rwa [alt_last, mul_inv_rev, group_mul, show nextColour e n = d from rfl, hinv] at hn
  obtain ⟨i,hi,hu'⟩ := colour_cross Q d u hu (fun hh =>
    (F8.root_nonneg_or_nonpos Q.cs _ hneg.1).2 ⟨hh,hneg.2⟩)
  have pu : grp Q w u = p := HXRF.grp_inv_apply Q w p
  have rv : grp Q w v = r := HXRF.grp_inv_apply Q w r
  have ne : simpleRoot i ≠ v := fun h => hd (pu.symm.trans ((congrArg (grp Q w) (hu'.trans h)).trans rv))
  have h₁ := front_alt Q F e n u v
  have h₂ := front_alt Q F e n v u
  change front Q F e (grp Q w u) (grp Q w v) = front Q F d u v at h₁
  change front Q F e (grp Q w v) (grp Q w u) = front Q F d v u at h₂
  rw [pu,rv,hu', (simple_front Q F d i hi v).1] at h₁
  rw [rv,pu,hu', (simple_front Q F d i hi v).2] at h₂
  have hc : e ≠ HXU06.jcol F := by dsimp [e]; cases HXU06.jcol F <;> decide
  simp only [front, if_neg hc] at h₁ h₂
  rw [h₁, h₂]
  constructor <;> linarith [hv.2 i, other_coordinate Q d v hv i ne]

private def oriented (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → B x y ≤ 0 ∧ B y x ≤ 0 ∧ (B x y = 0 ∨ B y x = 0)

private lemma oriented_flip (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : Set V) :
    oriented Q B.flip X ↔ oriented Q B X := by
  constructor <;> intro h x hx y hy hxy <;> exact h y hy x hx hxy.symm

private lemma source_rule (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (sym : ∀ a x, B a x + B x a = bf Q a x) (X A : Set V)
    (hX : X ⊆ roots Q.cs) (hA : A ⊆ X)
    (orth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0)
    (ori : oriented Q B X) (src : ∀ a ∈ A, ∀ y ∈ X, y ≠ a → B a y = 0) :
    oriented Q B (sA Q A '' X) ∧
    (∀ a ∈ A, ∀ y ∈ sA Q A '' X, y ≠ -a → B y (-a) = 0) ∧
    ∀ x ∈ X \ A, ∀ y ∈ X \ A, B (sA Q A x) (sA Q A y) = B x y := by
  classical
  have fin : A.Finite := (F70.Ncp.roots_finite Q.cs).subset (hA.trans hX)
  let S := fin.toFinset
  have mem (a : V) : a ∈ S ↔ a ∈ A := fin.mem_toFinset
  have act (x : V) : sA Q A x = x - ∑ a ∈ S, (2 * bf Q a x) • a := by
    exact congrArg (x - ·) (finsum_mem_eq_finite_toFinset_sum _ fin)
  have norm (a : V) (ha : a ∈ A) : bf Q a a = 1 := by
    obtain ⟨w,i,hw⟩ := hX (hA ha)
    rw [← hw]
    exact F16.Glue.geometricForm_root_self Q.cs w i
  have neg (a : V) (ha : a ∈ A) : sA Q A a = -a := by
    rw [act, Finset.sum_eq_single a]
    · rw [norm a ha]; module
    · intro b hb hn
      simp [orth b ((mem b).mp hb) a ha hn]
    · exact fun h => (h ((mem a).mpr ha)).elim
  have dual (a : V) (ha : a ∈ A) (x : V) :
      B a (sA Q A x) = -B x a ∧ B (sA Q A x) a = -B a x := by
    have diag := sym a a
    rw [norm a ha] at diag
    have hsum (L : V →ₗ[ℝ] ℝ) (off : ∀ b ∈ S, b ≠ a → L b = 0) :
        L (sA Q A x) = L x - (2 * bf Q a x) * L a := by
      rw [act, map_sub, map_sum, Finset.sum_eq_single a, map_smul, smul_eq_mul]
      · intro b hb ne
        simp [off b hb ne]
      · exact fun h => (h ((mem a).mpr ha)).elim
    have l := hsum (B a) (fun b hb h => src a ha b (hA ((mem b).mp hb)) h)
    have r := hsum (B.flip a) (fun b hb h => src b ((mem b).mp hb) a (hA ha) h.symm)
    simp only [LinearMap.flip_apply] at r
    constructor <;> nlinarith [sym a x, congrArg (bf Q a x * ·) diag]
  have outside (x : V) (hx : x ∈ X \ A) (y : V) (hy : y ∈ X \ A) :
      B (sA Q A x) (sA Q A y) = B x y := by
    have annih (z : V) (hz : z ∈ X \ A) (a : V) (ha : a ∈ S) : B a z = 0 :=
      src a ((mem a).mp ha) z hz.1 (fun e => hz.2 (e ▸ (mem a).mp ha))
    have hr (a : V) (ha : a ∈ S) : B (sA Q A x) a = 0 := by
      rw [(dual a ((mem a).mp ha) x).2, annih x hx a ha, neg_zero]
    rw [act y, map_sub, map_sum, Finset.sum_eq_zero (fun a ha => by simp [hr a ha]), sub_zero]
    change B.flip y (sA Q A x) = B x y
    rw [act, map_sub, map_sum, Finset.sum_eq_zero (fun a ha => by simp [annih y hy a ha]), sub_zero]
    rfl
  have inside (a : V) (ha : a ∈ A) (x : V) :
      B (sA Q A a) (sA Q A x) = B x a ∧ B (sA Q A x) (sA Q A a) = B a x := by
    rw [neg a ha]
    change B.flip (sA Q A x) (-a) = _ ∧ _ = _
    simp [map_neg, (dual a ha x).1, (dual a ha x).2]
  refine ⟨?_, ?_, outside⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    have hne : x ≠ y := fun h => hn (congrArg _ h)
    by_cases ax : x ∈ A
    · rw [(inside x ax y).1,(inside x ax y).2]
      exact ori y hy x hx hne.symm
    by_cases ay : y ∈ A
    · rw [(inside y ay x).2,(inside y ay x).1]
      exact ori y hy x hx hne.symm
    rw [outside x ⟨hx,ax⟩ y ⟨hy,ay⟩, outside y ⟨hy,ay⟩ x ⟨hx,ax⟩]
    exact ori x hx y hy hne
  · rintro a ha _ ⟨x,hx,rfl⟩ hn
    rw [← neg a ha, (inside a ha x).2]
    exact src a ha x hx (fun h => hn (h ▸ neg a ha))

lemma partE : DEFM.DEFM_E := by
  intro Q F
  exact source_rule Q (form Q F) (symm_E Q F)

lemma partG : DEFM.DEFM_G := by
  intro Q F X A hX hA orth ori src
  obtain ⟨ho,hs,hp⟩ := source_rule Q (form Q F).flip
    (fun a x => (add_comm _ _).trans (symm_E Q F a x)) X A hX hA orth
    ((oriented_flip Q (form Q F) X).mpr ori) src
  exact ⟨(oriented_flip Q (form Q F) _).mp ho, hs, fun x hx y hy => hp y hy x hx⟩

end HXDEFMAux

theorem DEFM.unitProof_DEFM : DEFM.UNIT_DEFM := by
  exact ⟨HXDEFMAux.partA, HXDEFMAux.partB, HXDEFMAux.partC,
    HXDEFMAux.partD, HXDEFMAux.partE, HXDEFMAux.partG⟩

namespace HXDZERAux

open F1 F16 F18 HXRF DIMC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem simple_mem (ch : DSYS.DSYS_C) (Q : CoxFactor)
    (X : Set (Q.B →₀ ℝ)) (i : Q.B) (hi : simpleRoot i ∈ RP Q X) :
    simpleRoot i ∈ Smp Q (PS Q 1 (RP Q X)) := by
  classical
  let A : Set (Q.B →₀ ℝ) := {simpleRoot i}
  have hA : A = {a | a ∈ PS Q 1 (RP Q X) ∧
      IsNegRoot Q (grp Q (Q.cs.simple i)⁻¹ a)} := by
    ext a
    constructor
    · intro h
      have he : a = simpleRoot i := h
      subst a
      refine ⟨⟨hi, ?_⟩, ?_⟩
      · rw [inv_one, U09pAux.grp_one]
        exact F8.Inv.simpleRoot_mem_positiveRoots Q.cs i
      · rw [Q.cs.inv_simple, show grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i
            from F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs i]
        exact ⟨(F8.neg_mem_roots_iff Q.cs _).2 hi.1,
          fun k => neg_nonpos.mpr ((F8.Inv.isNonneg_simpleRoot i) k)⟩
    · rintro ⟨h, hn⟩
      have hp := h.2
      rw [inv_one, U09pAux.grp_one] at hp
      rw [Q.cs.inv_simple] at hn
      change a = simpleRoot i
      apply F8.Inv.eq_simpleRoot_of_support Q.cs hp.1 hp.2 i
      intro l hli
      have hl := hn.2 l
      change F8.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) a l ≤ 0 at hl
      rw [F8.Inv.simple_apply_apply_of_ne Q.cs i a hli] at hl
      exact le_antisymm hl (hp.2 l)
  apply (ch Q X 1 (Q.cs.simple i) A hA ?_).1 (Set.mem_singleton _)
  rintro a (ha : a = _) b (hb : b = _) hab
  exact (hab (ha.trans hb.symm)).elim

theorem dominant_of_simple (systems : DSYS.DSYS_A) (Q : CoxFactor)
    (X : Set (Q.B →₀ ℝ)) (q : Q.B →₀ ℝ)
    (hq : ∀ z ∈ Smp Q (PS Q 1 (RP Q X)), 0 ≤ bf Q z q) :
    ∀ r ∈ PS Q 1 (RP Q X), 0 ≤ bf Q r q := by
  classical
  obtain ⟨g, I, hI, hexp⟩ := systems Q X 1
  intro r hr
  obtain ⟨c, hc, he⟩ := hexp r hr
  rw [he, LD4Aux.U09b2Aux.pair_comm]
  unfold bf
  rw [map_sum]
  apply Finset.sum_nonneg
  intro j hj
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg (hc j)
  change 0 ≤ bf Q q (grp Q g (simpleRoot j))
  rw [LD4Aux.U09b2Aux.pair_comm]
  apply hq
  rw [hI]
  exact ⟨j, hj, rfl⟩

end HXDZERAux

theorem DZER.unitProof_DZER : DZER.UNIT_DZER := by
  classical
  intro _ _ systems Q S hS i hi y hy hne
  letI : Group Q.G := Q.instGroup
  let X := HXRF.lam Q '' (↑S : Set (Q.B →₀ ℝ))
  have hs := HXDZERAux.simple_mem systems.2.2.1 Q X i hi
  obtain ⟨q, _, hq⟩ := (systems.2.2.2.1 Q X 1).1
    (fun z => if z = F16.simpleRoot i then (1 : ℝ) else 0)
  have hd := HXDZERAux.dominant_of_simple systems.1 Q X q (by
    intro z hz
    rw [hq z hz]
    split <;> norm_num)
  have hcoord (a) (ha : a ∈ S) : a i = 0 := by
    have h := hi.2 _ ⟨a, ha, rfl⟩
    rw [HXRF.LD4Aux.U09b2Aux.pair_comm, HXRF.LD4Aux.U09b2Aux.lam_pair] at h
    split at h <;> linarith
  apply (HXRF.LD4Aux.faceWall_of_clusterFlat HXRF.LD4Aux.cluster_flat) Q S i q hS hcoord
  · intro r hr hperp
    apply hd
    refine ⟨⟨hr.1, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hperp a ha
    · rw [inv_one, HXRF.U09pAux.grp_one]
      exact hr
  · rw [HXRF.LD4Aux.U09b2Aux.pair_comm, hq _ hs, if_pos rfl]
    norm_num
  · exact hy.1.1.1
  · exact fun a ha => hy.1.1.2 _ ⟨a, ha, rfl⟩
  · simpa [hne] using hq y hy

namespace HXDSORAux

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

noncomputable abbrev weights (S : Finset (Q.B →₀ ℝ)) := lam Q '' (↑S : Set (Q.B →₀ ℝ))

noncomputable abbrev system (S : Finset (Q.B →₀ ℝ)) :=
  Smp Q (PS Q 1 (RP Q (weights Q S)))

theorem pos_of_simple {S : Finset (Q.B →₀ ℝ)} {a : Q.B →₀ ℝ}
    (ha : a ∈ system Q S) : IsPosRoot Q a := by
  have h := ha.1.2
  simpa only [inv_one, U09b3Aux.one_apply] using h

theorem empty_oriented (ef : DEFM.UNIT_DEFM) (hz : DZER.DZER_A) (F : Refl) :
    ORd Q F (system Q ∅) := by
  classical
  have simple (x : Q.B →₀ ℝ) (hx : x ∈ system Q ∅) : ∃ i, x = simpleRoot i := by
    by_contra! h
    apply root_ne_zero Q.cs (pos_of_simple Q hx).1
    ext i
    apply hz Q ∅ (F16.gammaC_isComplex Q.cs Q.chi).1 i _ x hx (h i)
    exact ⟨simpleRoot_mem_roots Q.cs i, by simp⟩
  intro x hx y hy hxy
  obtain ⟨i,rfl⟩ := simple x hx
  obtain ⟨j,rfl⟩ := simple y hy
  have ij : i ≠ j := fun h => hxy (congrArg simpleRoot h)
  have coord : (simpleRoot j : Q.B →₀ ℝ) i = 0 := by
    simp [simpleRoot, ij]
  have hsum := (ef.1 Q F).2.2.2 (simpleRoot i) (simpleRoot j)
  have hle : bf Q (simpleRoot i) (simpleRoot j) ≤ 0 :=
    U22iAux.Diagram.gram_nonpos ij
  have hb := ef.2.1 Q F i (simpleRoot j)
  by_cases hi : InJ Q F i
  · have h := (hb.2 hi).1
    rw [coord, zero_div] at h
    exact ⟨by linarith, h.le, Or.inr h⟩
  · have h := (hb.1 hi).1
    rw [coord, zero_div] at h
    exact ⟨h.le, by linarith, Or.inl h⟩

theorem negative_restriction (sys : DSYS.UNIT_DSYS) (F : Refl)
    (S : Finset (Q.B →₀ ℝ)) (i : Q.B) (hi : -simpleRoot i ∈ S)
    (h : ORd Q F (system Q (S.erase (-simpleRoot i)))) : ORd Q F (system Q S) := by
  classical
  let T := S.erase (-simpleRoot i)
  let X := weights Q T
  have w : weights Q S = insert (lam Q (-simpleRoot i)) X := by
    change lam Q '' (↑S : Set _) = _
    conv_lhs => rw [← Finset.insert_erase hi, Finset.coe_insert, Set.image_insert_eq]
  have cut : RP Q (weights Q S) = RP Q (insert (omegaV Q i) X) := by
    rw [w, LD3AAux.lam_negative_simple]
    ext a
    change (_ ∧ ∀ v ∈ insert _ X, bf Q a v = 0) ↔ (_ ∧ ∀ v ∈ insert _ X, bf Q a v = 0)
    simp only [Set.forall_mem_insert]
    have hc : ((if Q.chi.colour i then -1 else 1 : ℝ)/2) ≠ 0 := by split <;> norm_num
    simp [bf, map_smul, smul_eq_mul, hc]
  have dom : ∀ a ∈ system Q T, 0 ≤ bf Q a (omegaV Q i) := by
    intro a ha
    rw [U09b2Aux.omega_pair]
    exact (pos_of_simple Q ha).2 i
  have sub (a) (ha : a ∈ system Q S) : a ∈ system Q T := by
    change a ∈ Smp Q (PS Q 1 (RP Q (weights Q S))) at ha
    rw [cut, sys.2.1 Q X 1 (omegaV Q i) dom] at ha
    exact ha.1
  exact fun x hx y hy => h x (sub x hx) y (sub y hy)

noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

theorem lam_col (d : Bool) (a : Q.B →₀ ℝ) :
    lam Q (col Q d a) = -(col Q (!d) (lam Q a)) := by
  cases d
  · exact U09b3Aux.lam_cKb Q .SR a
  · exact U09b3Aux.lam_cKb Q .S a

theorem positive_image_face (d : Bool) (S : Finset (Q.B →₀ ℝ))
    (hs : S ∈ gammaC Q.chi) (hp : ∀ a ∈ S, IsPosRoot Q a) :
    S.image (col Q d) ∈ gammaC Q.chi := by
  classical
  have ne (a) (ha : a ∈ S) (i : Q.B) : a ≠ -simpleRoot i := by
    intro h
    have hn := (hp a ha).2 i
    rw [h] at hn
    norm_num [simpleRoot] at hn
  cases d
  · convert F44.JvSR.srphi_gammaC Q.cs Q.irr Q.chi S hs using 1
    ext z
    simp only [Finset.mem_image]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    have h : Sphi Q.chi (Rphi Q.chi a) = col Q false a :=
      F44.Vert.srphi_other Q.cs Q.chi (((F44.Bridge.mem_gammaC_iff _ _).1 hs).1 ha)
        (fun ⟨i, _, e⟩ => ne a ha i e)
    rw [h]
  · convert F44.JvS.sphi_gammaC Q.cs Q.irr Q.chi S hs using 1
    ext z
    simp only [Finset.mem_image]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    have h : Sphi Q.chi a = col Q true a :=
      U09b3Aux.s_root Q (fun ⟨i, _, e⟩ => ne a ha i e)
    rw [h]

theorem span_col (d : Bool) {P R : Set (Q.B →₀ ℝ)}
    (h : ∀ x ∈ P, col Q d x ∈ R) {a : Q.B →₀ ℝ}
    (ha : a ∈ Submodule.span NNReal P) : col Q d a ∈ Submodule.span NNReal R := by
  apply Submodule.span_induction (p := fun x _ => col Q d x ∈ Submodule.span NNReal R)
    _ _ _ _ ha
  · exact fun x hx => Submodule.subset_span (h x hx)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    change col Q d ((c : ℝ) • x) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

theorem smp_col (d : Bool) {P R : Set (Q.B →₀ ℝ)}
    (h : ∀ x, col Q d x ∈ R ↔ x ∈ P) {a : Q.B →₀ ℝ} (ha : a ∈ Smp Q P) :
    col Q d a ∈ Smp Q R := by
  refine ⟨(h a).2 ha.1, fun hs => ha.2 ?_⟩
  have back (x) (hx : x ∈ R \ {col Q d a}) : col Q d x ∈ P \ {a} := by
    refine ⟨(h _).1 (by
      rw [show col Q d (col Q d x) = x from U09b3Aux.col_col Q d x]
      exact hx.1), ?_⟩
    intro eq
    have e : col Q d x = a := eq
    exact hx.2 ((U09b3Aux.col_col Q d x).symm.trans (congrArg (col Q d) e))
  simpa only [U09b3Aux.col_col] using span_col Q d back hs

theorem moved_simple (d : Bool) (S : Finset (Q.B →₀ ℝ)) {a : Q.B →₀ ℝ}
    (ha : a ∈ system Q S) :
    col Q (!d) a ∈ Smp Q (PS Q (Q.chi.prod (!d)) (RP Q (weights Q (S.image (col Q d))))) := by
  classical
  let k := !d
  have rp (x) : col Q k x ∈ RP Q (weights Q (S.image (col Q d))) ↔ x ∈ RP Q (weights Q S) := by
    have pair (b) : bf Q (col Q k x) (lam Q (col Q d b)) = -bf Q x (lam Q b) := by
      rw [lam_col]
      change (F16.CoxeterMatrix.geometricForm Q.M _ ) (-_) = -_
      rw [map_neg]
      exact congrArg Neg.neg (geometricForm_geometricRepresentation Q.cs (Q.chi.prod k) x (lam Q b))
    constructor
    · intro ⟨hr, hh⟩
      refine ⟨?_, ?_⟩
      · have hr' := geometricRepresentation_mem_roots Q.cs (Q.chi.prod k) hr
        exact U09b3Aux.col_col Q k x ▸ hr'
      · rintro _ ⟨b,hb,rfl⟩
        have eq := hh _ ⟨col Q d b, Finset.mem_image_of_mem _ hb, rfl⟩
        rwa [pair, neg_eq_zero] at eq
    · intro ⟨hr,hh⟩
      refine ⟨geometricRepresentation_mem_roots Q.cs _ hr, ?_⟩
      rintro _ ⟨b,hb,rfl⟩
      obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hb
      rw [← et, pair, hh _ ⟨t,ht,rfl⟩, neg_zero]
  apply smp_col Q k _ ha
  intro x
  change (_ ∧ IsPosRoot Q (grp Q (Q.chi.prod k)⁻¹ (col Q k x))) ↔
    (_ ∧ IsPosRoot Q (grp Q (1 : Q.G)⁻¹ x))
  rw [rp, U09b2Aux.prod_inv, U09b3Aux.col_col, inv_one, U09b3Aux.one_apply]

theorem oriented_of_step (sys : DSYS.UNIT_DSYS) (ef : DEFM.UNIT_DEFM) (hz : DZER.DZER_A)
    (F : Refl) (d : Bool) (S : Finset (Q.B →₀ ℝ))
    (hface : S.image (col Q d) ∈ gammaC Q.chi)
    (hor : ORd Q F (system Q (S.image (col Q d)))) : ORd Q F (system Q S) := by
  classical
  let T := S.image (col Q d)
  let k := !d
  let X := weights Q T
  let A := {a | a ∈ PS Q 1 (RP Q X) ∧ IsNegRoot Q (grp Q (Q.chi.prod k)⁻¹ a)}
  have classify (a : Q.B →₀ ℝ) (ha : a ∈ A) : ∃ i, Q.chi.colour i = k ∧ a = simpleRoot i := by
    have hp := ha.1.2
    rw [inv_one, U09b3Aux.one_apply] at hp
    have hn := ha.2
    rw [U09b2Aux.prod_inv] at hn
    apply U09b2Aux.colour_cross Q k a hp
    intro hall
    exact root_ne_zero Q.cs hn.1 (Finsupp.ext fun i => le_antisymm (hn.2 i) (hall i))
  have orth (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hne : a ≠ b) : bf Q a b = 0 := by
    obtain ⟨i,hi,rfl⟩ := classify _ ha
    obtain ⟨j,hj,rfl⟩ := classify _ hb
    exact geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hne (congrArg simpleRoot e)) (hi.trans hj.symm)
  obtain ⟨sub, chamber⟩ := sys.2.2.1 Q X 1 (Q.chi.prod k) A rfl orth
  have allroot (a) (ha : a ∈ system Q T) : a ∈ roots Q.cs := ha.1.1.1
  have ho : ORd Q F (sA Q A '' system Q T) := by
    by_cases hc : k = HXU06.jcol F
    · apply (ef.2.2.2.2.2 Q F _ A allroot sub orth hor ?_).1
      intro a ha y hy hne
      obtain ⟨i,hi,rfl⟩ := classify _ ha
      have hJ : InJ Q F i := hi.trans hc
      rw [((ef.2.1 Q F i y).2 hJ).1, hz Q T hface i ha.1.1 y hy hne, zero_div]
    · apply (ef.2.2.2.2.1 Q F _ A allroot sub orth hor ?_).1
      intro a ha y hy hne
      obtain ⟨i,hi,rfl⟩ := classify _ ha
      have hJ : ¬InJ Q F i := fun e => hc (hi.symm.trans e)
      rw [((ef.2.1 Q F i y).1 hJ).1, hz Q T hface i ha.1.1 y hy hne, zero_div]
  have hc : ORd Q F (Smp Q (PS Q (Q.chi.prod k) (RP Q X))) := by
    rw [chamber]
    exact ho
  intro x hx y hy hne
  have hout := hc _ (moved_simple Q d S hy) _ (moved_simple Q d S hx)
    (fun e => hne (geometricRepresentation_apply_injective Q.cs _ e.symm))
  have flip (u v : Q.B →₀ ℝ) : EF Q F (col Q (!d) u) (col Q (!d) v) = EF Q F v u :=
    ef.2.2.1 Q F (!d) u v
  simpa only [flip y x, flip x y] using hout

theorem face_oriented (sys : DSYS.UNIT_DSYS) (ef : DEFM.UNIT_DEFM) (hz : DZER.DZER_A)
    (F : Refl) (S : Finset (Q.B →₀ ℝ)) (hs : S ∈ gammaC Q.chi) :
    ORd Q F (system Q S) := by
  classical
  suffices allFaces : ∀ n (T : Finset (Q.B →₀ ℝ)), T.card = n → T ∈ gammaC Q.chi →
      ORd Q F (system Q T) by exact allFaces _ S rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard ht
    by_contra hbad
    have positive (U : Finset (Q.B →₀ ℝ)) (hle : U.card ≤ n) (hu : U ∈ gammaC Q.chi)
        (hb : ¬ ORd Q F (system Q U)) (a) (ha : a ∈ U) : IsPosRoot Q a := by
      have hl := ((F44.Bridge.mem_gammaC_iff _ _).1 hu).1 ha
      rcases (mem_aPos Q.cs a).1 hl with hp | ⟨i,rfl⟩
      · exact hp
      · exact (hb (negative_restriction Q sys F U i ha
          (ih _ (lt_of_lt_of_le (Finset.card_erase_lt_of_mem ha) hle) _ rfl
            ((F16.gammaC_isComplex Q.cs Q.chi).2 U hu _ (Finset.erase_subset _ _))))).elim
    obtain ⟨a,ha⟩ : T.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hbad
      exact hbad (empty_oriented Q ef hz F)
    let path (m : ℕ) := T.image (U09b2Aux.transported Q m)
    have start : path 0 = T := by
      have h0 : U09b2Aux.transported Q 0 = id := by
        funext b
        change grp Q (1 : Q.G)⁻¹ b = b
        rw [inv_one, U09b3Aux.one_apply]
      simp [path, h0]
    have bound (m) : (path m).card ≤ n := hcard ▸ Finset.card_image_le
    have travel (m : ℕ) : path m ∈ gammaC Q.chi ∧ ¬ORd Q F (system Q (path m)) := by
      induction m with
      | zero => simpa only [start] using And.intro ht hbad
      | succ m hm =>
        let d := U09b2Aux.stepColour m
        have next : path (m+1) = (path m).image (col Q d) := by
          unfold path
          rw [Finset.image_image]
          exact Finset.image_congr fun b _ => U09b2Aux.transport_succ Q m b
        rw [next]
        have face := positive_image_face Q d _ hm.1 (positive _ (bound m) hm.1 hm.2)
        exact ⟨face, fun ho => hm.2 (oriented_of_step Q sys ef hz F d _ face ho)⟩
    obtain ⟨s⟩ := U09b2Aux.sweep_exists Q
    have last := travel Q.chi.order
    exact U09b2Aux.last_negative Q s a (positive T hcard.le ht hbad a ha)
      (positive _ (bound _) last.1 last.2 _ (Finset.mem_image_of_mem _ ha)).2

end HXDSORAux

theorem DSOR.unitProof_DSOR : DSOR.UNIT_DSOR := by
  intro sys ef hz Q F S hs
  exact HXDSORAux.face_oriented Q sys ef hz F S hs

namespace HXDMIDAux

open F1 F16 F18 HXRF RSIDE DIMC RSD

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl)

local notation "V" => Q.B →₀ ℝ

local notation "m" => mid Q

local notation "n" => Q.chi.order - 1 - mid Q

local notation "Y" => xw Q F (mid Q)

local notation "Z" => xw Q F (Q.chi.order - 1 - mid Q)

local notation "C" => grp Q (cJ Q F)

private theorem inv_cancel (g : Q.G) (a : V) : grp Q g⁻¹ (grp Q g a) = a := by
  simpa only [inv_inv] using grp_inv_apply Q g⁻¹ a

private theorem neg_pos (a : V) : IsPosRoot Q (-a) ↔ IsNegRoot Q a := by
  simp [IsPosRoot, IsNegRoot, F16.Glue.neg_mem_roots_iff]

private theorem sign_complement {a : V} (ha : a ∈ roots Q.cs) :
    IsNegRoot Q a ↔ ¬ IsPosRoot Q a := by
  constructor
  · intro hn hp
    exact root_ne_zero' Q ha (Finsupp.ext fun i => le_antisymm (hn.2 i) (hp.2 i))
  · intro hp
    rcases U09pAux.sign_root Q ha with h | h
    · exact (hp h).elim
    · exact (neg_pos Q a).mp h

private theorem phi_neg (q a : V) : -a ∈ PhiG Q q ↔ a ∈ PhiG Q q := by
  simp [PhiG, F16.Glue.neg_mem_roots_iff, bf]

private theorem rp_single (q : V) : RP Q {q} = PhiG Q q := by
  ext a
  simp [RP, PhiG]

private theorem cj_q {q : V} (hq : FRC.QJ0 Q F q) : C q = q := by
  ext i
  rw [cJ, U09b2Aux.colour_act]
  split_ifs with hi
  · rw [U09b2Aux.pair_comm, hq i ((HXU06.U06rAux.inJ_iff Q F i).mpr hi)]
    ring
  · simp

private theorem side_neg (g : Q.G) {a : V} (hr : a ∈ roots Q.cs) :
    IsPosRoot Q (grp Q g⁻¹ (-a)) ↔ ¬IsPosRoot Q (grp Q g⁻¹ a) := by
  rw [map_neg, neg_pos, sign_complement Q (U07Aux.root_action Q _ _ hr)]

private theorem inv_iff (g : Q.G) {a : V} (hp : IsPosRoot Q a) :
    InInv Q g a ↔ ¬IsPosRoot Q (grp Q g⁻¹ a) := by
  rw [InInv, and_iff_right hp, sign_complement Q (U07Aux.root_action Q _ _ hp.1)]

private theorem middle_mem (hs : SLC.SLC_A) (q a : V) :
    a ∈ MidA Q F q ↔ a ∈ PhiG Q q ∧ IsPosRoot Q (grp Q Y⁻¹ a) ∧
      ¬ IsPosRoot Q (grp Q Z⁻¹ a) := by
  classical
  change (-a ∈ PhiG Q q ∧ InInv Q Y (-a) ∧ ¬ InInv Q Z (-a)) ↔ _
  rw [phi_neg]
  constructor
  · rintro ⟨ha, h, hn⟩
    have hp := h.1
    rw [inv_iff Q Y hp, side_neg Q Y ha.1, not_not] at h
    rw [inv_iff Q Z hp, side_neg Q Z ha.1, not_not] at hn
    exact ⟨ha,h,hn⟩
  · rintro ⟨ha, h, hn⟩
    have hp : IsPosRoot Q (-a) := by
      rcases U09pAux.sign_root Q ha.1 with pos | neg
      · have hz := (inv_iff Q Z pos).mpr hn
        have hy := (hs Q F).1 n m a (by unfold mid; omega) (by unfold mid; omega) hz
        exact ((inv_iff Q Y pos).mp hy h).elim
      · exact neg
    rw [inv_iff Q Y hp, inv_iff Q Z hp, side_neg Q Y ha.1, side_neg Q Z ha.1]
    exact ⟨ha,fun z => z h,fun z => z hn⟩

private theorem alt_last (k : ℕ) (d : Bool) :
    ∃ e, alt Q d (k+1) = alt Q d k * Q.chi.prod e := by
  induction k generalizing d with
  | zero => exact ⟨d, by simp [alt]⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih (!d)
    exact ⟨e, by simpa only [alt, mul_assoc] using congrArg (Q.chi.prod d * ·) he⟩

private theorem middle_orth (hs : SLC.SLC_A) (q : V) :
    ∀ a ∈ MidA Q F q, ∀ b ∈ MidA Q F q, a ≠ b → bf Q a b = 0 := by
  intro a ha b hb hab
  have side := middle_mem Q F hs q
  have am := (side a).mp ha
  have bm := (side b).mp hb
  have ne : m ≠ n := fun e => am.2.2 (e ▸ am.2.1)
  have succ : m = n + 1 := by unfold mid at *; omega
  obtain ⟨e, hl⟩ := alt_last Q n (!(HXU06.jcol F))
  have last : Y = Z * Q.chi.prod e := by
    change alt Q _ m = alt Q _ n * _
    conv_lhs => rw [succ]
    exact hl
  have cross (r : V) (p : IsPosRoot Q (grp Q Y⁻¹ r)) (z : ¬IsPosRoot Q (grp Q Z⁻¹ r)) :
      ∃ i, Q.chi.colour i = e ∧ grp Q Y⁻¹ r = simpleRoot i := by
    by_contra! h
    have hpos := U09pAux.colour_positive_except Q e p h
    apply z
    have eqn : Q.chi.prod e * Y⁻¹ = Z⁻¹ := by rw [last, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rwa [← U01Aux.grp_mul, eqn] at hpos
  obtain ⟨i, hi, ai⟩ := cross a am.2.1 am.2.2
  obtain ⟨j, hj, bj⟩ := cross b bm.2.1 bm.2.2
  have ij : i ≠ j := fun eq => hab (U09pAux.grp_inj Q Y⁻¹ (ai.trans ((congrArg simpleRoot eq).trans bj.symm)))
  change F16.CoxeterMatrix.geometricForm Q.M a b = 0
  rw [← U07Aux.form_invariant Q Y⁻¹ a b, ai, bj]
  exact U01Aux.form_simpleRoot_same_colour Q (hi.trans hj.symm) ij

private theorem simple_change (hs : SLC.SLC_A) (hd : DSYS.DSYS_C) (q : V) :
    MidA Q F q ⊆ Dl Q F q ∧
    Smp Q (PS Q Z (PhiG Q q)) = sA Q (MidA Q F q) '' Dl Q F q := by
  have h := hd Q {q} Y Z (MidA Q F q)
  rw [rp_single] at h
  refine h ?_ (middle_orth Q F hs q)
  ext a
  rw [middle_mem Q F hs]
  change _ ↔ (a ∈ PhiG Q q ∧ IsPosRoot Q (grp Q Y⁻¹ a)) ∧ IsNegRoot Q (grp Q Z⁻¹ a)
  constructor
  · rintro ⟨hr,hy,hz⟩
    exact ⟨⟨hr,hy⟩,(sign_complement Q (U07Aux.root_action Q _ _ hr.1)).mpr hz⟩
  · rintro ⟨⟨hr,hy⟩,hz⟩
    exact ⟨hr,hy,(sign_complement Q (U07Aux.root_action Q _ _ hr.1)).mp hz⟩

private noncomputable abbrev turn : V →ₗ[ℝ] V := -C

private theorem turn_twice (a : V) : turn Q F (turn Q F a) = a := by
  simp only [turn, LinearMap.neg_apply, map_neg, neg_neg]
  exact U07Aux.block_involution Q _ a

private theorem side_turn (hs : SLC.UNIT_SLC) (a : V) :
    IsPosRoot Q (grp Q Z⁻¹ (turn Q F a)) ↔ IsPosRoot Q (grp Q Y⁻¹ a) := by
  let w := longest Q.cs Set.univ
  have hh : 0 < Q.chi.order := orderOf_pos _
  have hm : m+1 ≤ Q.chi.order := by unfold mid; omega
  have hw : Z = cJ Q F * Y * w := by
    have h := (hs.2.2.1 Q F).1 (m+1) hm
    rw [show Q.chi.order - (m+1) = n by omega] at h
    exact h.symm
  have hfull : xw Q F Q.chi.order = w := by
    simpa [uw, alt] using ((hs.2.2.1 Q F).1 0 (Nat.zero_le _)).symm
  have flip (x : V) (h : IsPosRoot Q x) : IsPosRoot Q (-grp Q w⁻¹ x) := by
    apply (neg_pos Q _).mpr
    have e := ((hs.1 Q F).2.1 x h).2
    rwa [hfull] at e
  have iff_flip (x : V) : IsPosRoot Q (-grp Q w⁻¹ x) ↔ IsPosRoot Q x := by
    refine ⟨fun h => ?_, flip x⟩
    have e := flip _ h
    simp only [map_neg, neg_neg] at e
    have he : grp Q w⁻¹ (grp Q w⁻¹ x) = x := by
      nth_rw 1 [show w⁻¹ = w from U01Aux.longest_inv16 Q]
      exact grp_inv_apply Q w x
    rwa [he] at e
  change IsPosRoot Q (grp Q Z⁻¹ (-C a)) ↔ _
  rw [hw, mul_inv_rev, mul_inv_rev, map_neg, U01Aux.grp_mul, U01Aux.grp_mul, inv_cancel]
  exact iff_flip _

private theorem phi_cj (q : V) (hq : FRC.QJ0 Q F q) {a : V} (ha : a ∈ PhiG Q q) :
    C a ∈ PhiG Q q := by
  refine ⟨U07Aux.root_action Q _ _ ha.1, ?_⟩
  calc
    bf Q (C a) q = bf Q (C a) (C q) := by rw [cj_q Q F hq]
    _ = bf Q a q := U07Aux.form_invariant Q _ _ _
    _ = 0 := ha.2

private theorem turn_system (hs : SLC.UNIT_SLC) {q : V} (hq : FRC.QJ0 Q F q) (a : V) :
    turn Q F a ∈ PS Q Z (PhiG Q q) ↔ a ∈ PS Q Y (PhiG Q q) := by
  have trans {x : V} (hx : x ∈ PhiG Q q) : turn Q F x ∈ PhiG Q q :=
    (phi_neg Q q _).mpr (phi_cj Q F q hq hx)
  constructor
  · rintro ⟨ha, hp⟩
    exact ⟨turn_twice Q F a ▸ trans ha, (side_turn Q F hs a).mp hp⟩
  · rintro ⟨ha, hp⟩
    exact ⟨trans ha,(side_turn Q F hs a).mpr hp⟩

private theorem turn_simple (hs : SLC.UNIT_SLC) {q a : V} (hq : FRC.QJ0 Q F q)
    (ha : a ∈ Dl Q F q) : turn Q F a ∈ Smp Q (PS Q Z (PhiG Q q)) := by
  refine ⟨(turn_system Q F hs hq a).mpr ha.1, ?_⟩
  intro h
  apply ha.2
  let S := Submodule.span NNReal (PS Q Y (PhiG Q q) \ {a})
  have H : Submodule.span NNReal (PS Q Z (PhiG Q q) \ {turn Q F a}) ≤
      S.comap ((turn Q F).restrictScalars NNReal) := by
    apply Submodule.span_le.mpr
    intro x hx
    change turn Q F x ∈ S
    apply Submodule.subset_span
    refine ⟨(turn_system Q F hs hq _).mp ?_, ?_⟩
    · simpa only [turn_twice] using hx.1
    · intro eq
      change turn Q F x = a at eq
      apply hx.2
      change x = turn Q F a
      rw [← eq, turn_twice]
  have h' : turn Q F (turn Q F a) ∈ S := H h
  rwa [turn_twice] at h'

private theorem cj_middle (hs : SLC.UNIT_SLC) {q a : V} (hq : FRC.QJ0 Q F q)
    (ha : a ∈ MidA Q F q) : C a ∈ MidA Q F q := by
  obtain ⟨hr,hy,hz⟩ := (middle_mem Q F hs.1 q a).mp ha
  have hc := phi_cj Q F q hq hr
  apply (middle_mem Q F hs.1 q _).mpr
  have rev := side_turn Q F hs (turn Q F a)
  rw [turn_twice] at rev
  have one := side_turn Q F hs a
  change IsPosRoot Q (grp Q Z⁻¹ (-C a)) ↔ _ at one
  change _ ↔ IsPosRoot Q (grp Q Y⁻¹ (-C a)) at rev
  rw [side_neg Q Z hc.1] at one
  rw [side_neg Q Y hc.1] at rev
  exact ⟨hc, Classical.byContradiction (fun h => hz (rev.mpr h)), one.mpr hy⟩

private noncomputable def reflectSet (T : Finset V) (x : V) : V :=
  x - ∑ a ∈ T, (2 * bf Q a x) • a

private theorem finite_middle (hs : SLC.SLC_A) (q : V) : (MidA Q F q).Finite := by
  apply (U09pAux.allRoots Q).finite_toSet.subset
  intro a ha
  exact (U09pAux.mem_allRoots Q).mpr ((middle_mem Q F hs q a).mp ha).1.1

private theorem sA_fin {A : Set V} (h : A.Finite) (x : V) :
    sA Q A x = reflectSet Q h.toFinset x := by
  simp only [sA, reflectSet, finsum_mem_eq_finite_toFinset_sum _ h]

private theorem reflect_pair (T : Finset V) (a x : V) :
    bf Q a (reflectSet Q T x) = bf Q a x - ∑ b ∈ T, (2 * bf Q b x) * bf Q a b := by
  simp [reflectSet, bf, map_sub, map_sum, map_smul]

private theorem reflect_group (T : Finset V) (rootsT : ∀ a ∈ T, a ∈ roots Q.cs)
    (orth : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → bf Q a b = 0) :
    ∃ g : Q.G, ∀ x, grp Q g x = reflectSet Q T x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun x => by simp [reflectSet]⟩
  | @insert a T ha ih =>
    obtain ⟨g, hg⟩ := ih (fun b hb => rootsT b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc => orth b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
    refine ⟨rootRefl Q.cs a * g, fun x => ?_⟩
    have hpair : bf Q a (reflectSet Q T x) = bf Q a x := by
      rw [reflect_pair, Finset.sum_eq_zero, sub_zero]
      intro b hb
      rw [orth a (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb)
        (fun e => ha (e.symm ▸ hb)), mul_zero]
    rw [U01Aux.grp_mul, hg, U09pAux.rootRefl_action Q (rootsT _ (Finset.mem_insert_self ..))]
    change reflectSet Q T x - (2 * bf Q a (reflectSet Q T x)) • a = _
    rw [hpair]
    simp only [reflectSet, Finset.sum_insert ha]
    abel

private theorem root_norm {a : V} (ha : a ∈ roots Q.cs) : bf Q a a = 1 := by
  obtain ⟨g,i,e⟩ := ha
  change grp Q g (simpleRoot i) = a at e
  rw [← e]
  exact (U07Aux.form_invariant Q g _ _).trans (U01Aux.form_simpleRoot_self Q i)

private theorem reflect_middle (hs : SLC.SLC_A) (q : V) :
    (∃ g : Q.G, grp Q g q = q ∧ ∀ x, sA Q (MidA Q F q) x = grp Q g x) ∧
    (∀ a ∈ MidA Q F q, ∀ x, bf Q a (sA Q (MidA Q F q) x) = -bf Q a x) ∧
    (∀ a ∈ MidA Q F q, sA Q (MidA Q F q) a = -a) ∧
    (∀ x, sA Q (MidA Q F q) (sA Q (MidA Q F q) x) = x) ∧
    (∀ x, sA Q (MidA Q F q) x = x ↔ ∀ a ∈ MidA Q F q, bf Q a x = 0) := by
  classical
  let A := MidA Q F q
  have fin := finite_middle Q F hs q
  let T := fin.toFinset
  have mem (a : V) : a ∈ T ↔ a ∈ A := fin.mem_toFinset
  have hr {a : V} (ha : a ∈ A) := ((middle_mem Q F hs q a).mp ha).1
  have orth := middle_orth Q F hs q
  have calcA (x : V) : sA Q A x = reflectSet Q T x := sA_fin Q fin x
  have calcPair (a : V) (ha : a ∈ A) (x : V) : bf Q a (sA Q A x) = -bf Q a x := by
    rw [calcA, reflect_pair, Finset.sum_eq_single a]
    · rw [root_norm Q (hr ha).1]; ring
    · intro b hb hne
      rw [orth a ha b ((mem b).mp hb) hne.symm, mul_zero]
    · exact fun h => (h ((mem a).mpr ha)).elim
  obtain ⟨g,hg⟩ := reflect_group Q T (fun a ha => (hr ((mem a).mp ha)).1)
    (fun a ha b hb => orth a ((mem a).mp ha) b ((mem b).mp hb))
  have fixed {x : V} (h : ∀ a ∈ A, bf Q a x = 0) : sA Q A x = x := by
    rw [calcA, reflectSet, Finset.sum_eq_zero, sub_zero]
    intro a ha
    simp [h a ((mem a).mp ha)]
  refine ⟨⟨g,?_, fun x => (calcA x).trans (hg x).symm⟩,calcPair,?_,?_,?_⟩
  · rw [hg, ← calcA]
    exact fixed (fun a ha => (hr ha).2)
  · intro a ha
    rw [calcA, reflectSet, Finset.sum_eq_single a]
    · rw [root_norm Q (hr ha).1, mul_one, two_smul]; abel
    · intro b hb hne
      simp [orth b ((mem b).mp hb) a ha hne]
    · exact fun h => (h ((mem a).mpr ha)).elim
  · intro x
    change sA Q A (sA Q A x) = x
    rw [calcA (sA Q A x), reflectSet]
    have minus : ∑ a ∈ T, (2 * bf Q a (sA Q A x)) • a = -(∑ a ∈ T, (2 * bf Q a x) • a) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [calcPair a ((mem a).mp ha), mul_neg, neg_smul]
    rw [minus, calcA, reflectSet]; abel
  · intro x
    refine ⟨fun hx a ha => ?_,fixed⟩
    have he := calcPair a ha x
    rw [hx] at he
    linarith

private theorem chamber (hd : DSYS.DSYS_A) (q v : V) :
    v ∈ Dq Q F q ↔ v ∈ Submodule.span ℝ (PhiG Q q) ∧
      ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a v := by
  classical
  have negpair (a : V) : bf Q (-a) v = -bf Q a v := by simp [bf]
  constructor
  · rintro ⟨hv, sign⟩
    refine ⟨hv, fun a ha => ?_⟩
    obtain ⟨hr, hp⟩ := ha.1
    rcases U09pAux.sign_root Q hr.1 with h | h
    · exact (sign a hr h).2 (fun inv => (inv_iff Q Y h).mp inv hp)
    · have rat := (phi_neg Q q a).mpr hr
      have inv : InInv Q Y (-a) := (inv_iff Q Y h).mpr (fun neg => (side_neg Q Y hr.1).mp neg hp)
      have s := (sign (-a) rat h).1 inv
      rwa [negpair, mul_neg, neg_nonpos] at s
  · rintro ⟨hv, sign⟩
    obtain ⟨g,I,eqn,comb⟩ := hd Q {q} Y
    rw [rp_single] at eqn comb
    have allpos (a : V) (ha : a ∈ PS Q Y (PhiG Q q)) : 0 ≤ epsJ F * bf Q a v := by
      obtain ⟨c,hc,he⟩ := comb a ha
      rw [he]
      simp only [bf, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_nonneg
      intro i hi
      have hmem : grp Q g (simpleRoot i) ∈ Dl Q F q := by
        change _ ∈ Smp Q _
        rw [eqn]
        exact ⟨i,hi,rfl⟩
      have := mul_nonneg (hc i) (sign _ hmem)
      unfold bf at this
      nlinarith only [this]
    refine ⟨hv, fun a hr hp => ⟨fun inv => ?_,fun hn => ?_⟩⟩
    · have e := allpos (-a) ⟨(phi_neg Q q a).mpr hr, (side_neg Q Y hr.1).mpr ((inv_iff Q Y hp).mp inv)⟩
      rwa [negpair, mul_neg, neg_nonneg] at e
    · exact allpos a ⟨hr, Classical.byContradiction (fun h => hn ((inv_iff Q Y hp).mpr h))⟩

private theorem cone (rs : RSD_2) {q v : V} (hq : FRC.QJ0 Q F q) (hv : v ∈ Dq Q F q) :
    v ∈ FRC.C0v Q F ↔ C v = -v := by
  classical
  constructor
  · rintro ⟨x,hx,hs,he⟩
    rw [he, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : InJ Q F i
    · rw [map_smul, cJ, U01Aux.grp_prod_simpleRoot_same_colour Q _ ((HXU06.U06rAux.inJ_iff Q F i).mp h), smul_neg]
    · simp [hs i h]
  · intro h
    have coeff (i : Q.B) :
        v i = if Q.chi.colour i = HXU06.jcol F then bf Q (simpleRoot i) v else 0 := by
      have hey := congrArg (fun z : V => z i) h
      change grp Q (Q.chi.prod (HXU06.jcol F)) v i = -v i at hey
      rw [U09b2Aux.colour_act, U09b2Aux.pair_comm] at hey
      split_ifs at hey ⊢ <;> linarith
    refine ⟨fun i => 2 * (epsJ F * v i), ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ 2 * (epsJ F * v i)
      rw [coeff i]
      split_ifs with hi
      · exact mul_nonneg (by norm_num) ((rs Q F q hq).2.2 v hv i ((HXU06.U06rAux.inJ_iff Q F i).mpr hi))
      · simp
    · intro i hi
      change 2 * (epsJ F * v i) = 0
      rw [coeff i, ite_eq_right (fun h => hi ((HXU06.U06rAux.inJ_iff Q F i).mpr h))]
      ring
    · ext i
      simp only [Finsupp.smul_apply, smul_eq_mul, U01Aux.sum_simpleRoot_apply, Finset.mem_univ, ite_true]
      cases F <;> norm_num [epsJ] <;> ring

theorem middle_and_star (hs : SLC.UNIT_SLC) (hd : DSYS.UNIT_DSYS) : DMID.DMID_A := by
  intro Q F q hq
  let A := MidA Q F q
  obtain ⟨sub, changeS⟩ := simple_change Q F hs.1 hd.2.2.1 q
  obtain ⟨⟨u,huq,hu⟩,_,onA,square,_⟩ := reflect_middle Q F hs.1 q
  let g := u * cJ Q F
  have gq : grp Q g q = q := by rw [U01Aux.grp_mul, cj_q Q F hq, huq]
  have action (x : Q.B →₀ ℝ) : sig Q F q x = -grp Q g x := by
    rw [sig, hu, U01Aux.grp_mul]
  have turnAction (x : Q.B →₀ ℝ) : sig Q F q x = sA Q A (turn Q F x) := by
    change -(sA Q (MidA Q F q) _) = sA Q (MidA Q F q) (-_)
    rw [hu,hu,map_neg]
  have stable (a : Q.B →₀ ℝ) (ha : a ∈ Dl Q F q) : sig Q F q a ∈ Dl Q F q := by
    have ht := turn_simple Q F hs hq ha
    rw [changeS] at ht
    obtain ⟨b,hb,e⟩ := ht
    rw [turnAction, ← e]
    change sA Q (MidA Q F q) (sA Q (MidA Q F q) b) ∈ Dl Q F q
    rw [square]
    exact hb
  have sqg : g * g = 1 := by
    have H := hd.2.2.2.2 Q {q} (xw Q F (mid Q)) (g*g)
    rw [rp_single] at H
    refine (H (by simp [U01Aux.grp_mul, gq])).2 ?_
    intro a ha
    have e := stable _ (stable a ha)
    change grp Q (g*g) a ∈ Dl Q F q
    simpa only [action, map_neg, neg_neg, U01Aux.grp_mul] using e
  refine ⟨sub, middle_orth Q F hs.1 q, ?_, ?_, ⟨g,gq,action⟩, stable, ?_, chamber Q F hd.1 q⟩
  · intro x
    simp only [action, map_neg, neg_neg, ← U01Aux.grp_mul, sqg, U09pAux.grp_one]
  · intro x y
    simp only [action,bf,map_neg,LinearMap.neg_apply,neg_neg]
    exact U07Aux.form_invariant Q g x y
  · intro a ha
    have mem := cj_middle Q F hs hq ha
    rw [sig, onA _ mem, neg_neg]
    exact mem

theorem star_fixed_cone (hs : SLC.UNIT_SLC) (rs : RSD_2) : DMID.DMID_B := by
  intro Q F q hq v hv hstar
  obtain ⟨⟨g,_,hg⟩,_,_,square,fixed⟩ := reflect_middle Q F hs.1 q
  rw [cone Q F rs hq hv, ← fixed]
  change -(sA Q (MidA Q F q) (grp Q (cJ Q F) v)) = v at hstar
  constructor
  · intro h
    rw [h,hg,map_neg,neg_neg] at hstar
    rwa [hg]
  · intro h
    have e := congrArg (sA Q (MidA Q F q)) hstar
    have neg (x : Q.B →₀ ℝ) : sA Q (MidA Q F q) (-x) = -sA Q (MidA Q F q) x := by rw [hg,hg,map_neg]
    rw [neg,square,h] at e
    exact neg_eq_iff_eq_neg.mp e

end HXDMIDAux

theorem DMID.unitProof_DMID : DMID.UNIT_DMID := by
  intro hs rs hd
  exact ⟨HXDMIDAux.middle_and_star hs hd, HXDMIDAux.star_fixed_cone hs rs⟩

namespace HXDCHDAux

noncomputable section

open F1 F16 F18 HXRF RSIDE DIMC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private abbrev V (Q : CoxFactor) := Q.B →₀ ℝ

private abbrev simple (Q : CoxFactor) (X : Set (V Q)) (y : Q.G) :=
  Smp Q (PS Q y (RP Q X))

variable {Q : CoxFactor}

private theorem act_mul (g h : Q.G) (x : V Q) :
    grp Q (g*h) x = grp Q g (grp Q h x) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h x

private theorem inv_act (g : Q.G) (x : V Q) : grp Q g⁻¹ (grp Q g x) = x :=
  Representation.inv_self_apply _ _ _

private theorem bf_act (g : Q.G) (x y : V Q) :
    bf Q (grp Q g x) (grp Q g y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

private theorem bf_pull (g : Q.G) (a x : V Q) :
    bf Q a (grp Q g x) = bf Q (grp Q g⁻¹ a) x := by
  simpa only [grp_inv_apply] using bf_act g (grp Q g⁻¹ a) x

private theorem root_act (g : Q.G) {a : V Q} (ha : a ∈ roots Q.cs) :
    grp Q g a ∈ roots Q.cs := by
  obtain ⟨h,i,rfl⟩ := ha
  exact ⟨g*h, i, act_mul g h _⟩

private theorem rp_one (q : V Q) : RP Q {q} = RSD.PhiG Q q := by
  ext a
  simp [RP, RSD.PhiG]

private theorem simple_one (F : Refl) (q : V Q) :
    simple Q {q} (xw Q F (mid Q)) = Dl Q F q := by
  simp only [simple, Dl, rp_one]

private theorem oriented {X : Set (V Q)} (y : Q.G) {a : V Q} (ha : a ∈ RP Q X) :
    a ∈ PS Q y (RP Q X) ∨ -a ∈ PS Q y (RP Q X) := by
  have hr := root_act y⁻¹ ha.1
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hr).1 with hp | hn
  · exact Or.inl ⟨ha,hr,hp⟩
  · right
    refine ⟨⟨(F8.neg_mem_roots_iff Q.cs a).2 ha.1, ?_⟩, ?_⟩
    · intro x hx
      change ((F16.CoxeterMatrix.geometricForm Q.M) (-a)) x = 0
      simpa only [bf, map_neg, LinearMap.neg_apply, neg_eq_zero] using ha.2 x hx
    · rw [map_neg]
      exact ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr, fun i => neg_nonneg.mpr (hn i)⟩

private theorem positive_of_simple (hs : DSYS.DSYS_A) (X : Set (V Q)) (y : Q.G)
    {x : V Q} (hx : ∀ a ∈ simple Q X y, 0 ≤ bf Q a x)
    {r : V Q} (hr : r ∈ PS Q y (RP Q X)) : 0 ≤ bf Q r x := by
  obtain ⟨g,I,hI,hpos⟩ := hs Q X y
  obtain ⟨c,hc,rfl⟩ := hpos r hr
  simp only [bf, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hc i) (hx _ ?_)
  change grp Q g (simpleRoot i) ∈ Smp Q (PS Q y (RP Q X))
  rw [hI]
  exact ⟨i,hi,rfl⟩

private theorem perp_of_simple (hs : DSYS.DSYS_A) (X : Set (V Q)) (y : Q.G)
    {x : V Q} (hx : ∀ a ∈ simple Q X y, bf Q a x = 0)
    {a : V Q} (ha : a ∈ RP Q X) : bf Q a x = 0 := by
  have pos {b : V Q} (hb : b ∈ PS Q y (RP Q X)) : bf Q b x = 0 := by
    apply le_antisymm _ (positive_of_simple hs X y (fun c hc => (hx c hc).ge) hb)
    have hn := positive_of_simple hs X y (x := -x) (fun c hc => by
      change 0 ≤ (F16.CoxeterMatrix.geometricForm Q.M c) (-x)
      rw [map_neg, show (F16.CoxeterMatrix.geometricForm Q.M c) x = 0 from hx c hc]
      simp) hb
    simpa [bf] using hn
  rcases oriented y ha with h | h
  · exact pos h
  · simpa [bf] using pos h

private theorem stabilizer_fixes_perp (hs : DSYS.DSYS_A) (hu : DSYS.DSYS_E)
    (X : Set (V Q)) (y z : Q.G) (hz : ∀ t ∈ X, grp Q z t = t)
    {x : V Q} (hx : ∀ a ∈ simple Q X y, bf Q a x = 0) : grp Q z x = x := by
  apply (hu Q X y z hz).1 x (fun a ha => (hx a ha).ge)
  intro a ha
  rw [bf_pull]
  exact (perp_of_simple hs X y hx (a := grp Q z⁻¹ a) ⟨root_act _ ha.1.1.1, by
    intro t ht
    rw [← bf_pull, hz t ht]
    exact ha.1.1.2 t ht⟩).ge

private theorem bf_scale (a x : V Q) (t : ℝ) : bf Q a (t • x) = t * bf Q a x := by
  simp [bf]

private theorem eps_sq (F : Refl) : epsJ F * epsJ F = 1 := by cases F <;> norm_num [epsJ]

private theorem eps_ne (F : Refl) : epsJ F ≠ 0 := by cases F <;> norm_num [epsJ]

private theorem regular_perp {q d : V Q} {w : Q.G} (hd : CHT.RegE Q q w d)
    {a : V Q} (ha : a ∈ RSD.PhiG Q q) (had : bf Q a d = 0)
    {x : V Q} (hx : CHT.InE Q w x) : bf Q a x = 0 := by
  by_contra hn
  exact hd.2 a ha ⟨x,hx,hn⟩ had

private theorem face_roots {q d : V Q} {w : Q.G} (F : Refl)
    (hw : FRC.Ell Q q w) (hd : CHT.RegE Q q w d) :
    RP Q (insert (epsJ F • d) {q}) = RP Q {x | grp Q w x = x ∨ grp Q w x = -x} := by
  have hwq := (hw q).2 (fun _ ha => ha.2)
  ext a
  constructor
  · rintro ⟨ha,h⟩
    have haq : a ∈ RSD.PhiG Q q := ⟨ha, h q (by simp)⟩
    have had := h _ (Set.mem_insert ..)
    rw [bf_scale, mul_eq_zero] at had
    refine ⟨ha, fun x hx => ?_⟩
    rcases hx with hf | he
    · exact (hw x).1 hf a haq
    · exact regular_perp hd haq (had.resolve_left (eps_ne F)) he
  · rintro ⟨ha,h⟩
    refine ⟨ha, ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · rw [bf_scale, h d (Or.inr hd.1), mul_zero]
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact h _ (Or.inl hwq)

private theorem simple_face (hb : DSYS.DSYS_B) {F : Refl} {q d : V Q}
    (hdom : ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a d) :
    simple Q (insert (epsJ F • d) {q}) (xw Q F (mid Q)) =
      {a | a ∈ Dl Q F q ∧ bf Q a d = 0} := by
  have h := hb Q {q} (xw Q F (mid Q)) (epsJ F • d) (by
    intro a ha
    rw [bf_scale]
    exact hdom a ((simple_one F q) ▸ ha))
  simpa only [simple, Dl, rp_one, bf_scale, mul_eq_zero,
    (eps_ne F), false_or] using h

private abbrev vanishes (Q : CoxFactor) (F : Refl) (q d x : V Q) :=
  ∀ b ∈ Dl Q F q, bf Q b d = 0 → bf Q b x = 0

private theorem chamber_factor (hs : DSYS.UNIT_DSYS) {F : Refl} {q d : V Q} {w : Q.G}
    (hw : FRC.Ell Q q w) (hd : CHT.RegE Q q w d)
    (hdom : ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a d)
    (invol : ∀ x, sig Q F q (sig Q F q x) = x)
    (iso : ∀ x y, bf Q (sig Q F q x) (sig Q F q y) = bf Q x y)
    (hg : ∃ g : Q.G, grp Q g q = q ∧ ∀ x, sig Q F q x = -grp Q g x)
    (perm : ∀ a ∈ Dl Q F q, sig Q F q a ∈ Dl Q F q) :
    sig Q F q d = d ∧ ∃ z : Q.G, (∀ x, vanishes Q F q d x → grp Q z x = x) ∧
      ∀ x, grp Q w x = -sig Q F q (grp Q z x) := by
  obtain ⟨g,hgq,hg⟩ := hg
  let z := g⁻¹*w
  have hwq := (hw q).2 (fun _ ha => ha.2)
  have hzq : grp Q z q = q := by
    rw [show z = g⁻¹*w from rfl, act_mul, hwq]
    simpa only [hgq] using inv_act g q
  have spec (x : V Q) : grp Q w x = -sig Q F q (grp Q z x) := by
    rw [hg, neg_neg, ← act_mul]
    simp [z]
  have hzd : grp Q z d = sig Q F q d := by
    have h := spec d
    rw [hd.1, neg_inj] at h
    exact ((congrArg (sig Q F q) h).trans (invol _)).symm
  have hp (a x : V Q) : bf Q a (sig Q F q x) = bf Q (sig Q F q a) x := by
    simpa only [invol] using iso (sig Q F q a) x
  have fixedScaled := (hs.2.2.2.2 Q {q} (xw Q F (mid Q)) z (by simpa using hzq)).1
    (epsJ F • d) (by
      intro a ha
      rw [bf_scale]
      exact hdom _ ((simple_one F q) ▸ ha)) (by
      intro a ha
      rw [map_smul, bf_scale, hzd, hp]
      exact hdom _ (perm _ ((simple_one F q) ▸ ha)))
  rw [map_smul] at fixedScaled
  have fixed : grp Q z d = d := (smul_right_injective _ (eps_ne F)) fixedScaled
  refine ⟨hzd.symm.trans fixed, z, ?_, spec⟩
  intro x hx
  apply stabilizer_fixes_perp hs.1 hs.2.2.2.2 (insert (epsJ F • d) {q}) (xw Q F (mid Q)) z
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · rw [map_smul, fixed]
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact hzq
  · intro a ha
    rw [simple_face hs.2.1 hdom] at ha
    exact hx a ha.1 ha.2

private theorem star_coordinates {F : Refl} {q d : V Q} {w : Q.G}
    (hw : FRC.Ell Q q w)
    (invol : ∀ x, sig Q F q (sig Q F q x) = x)
    (iso : ∀ x y, bf Q (sig Q F q x) (sig Q F q y) = bf Q x y)
    (perm : ∀ a ∈ Dl Q F q, sig Q F q a ∈ Dl Q F q)
    (sd : sig Q F q d = d)
    (ws : ∀ x, vanishes Q F q d x → grp Q w x = -sig Q F q x)
    {x : V Q} (hx : vanishes Q F q d x) :
    (∀ a ∈ Dl Q F q, bf Q a (sig Q F q x) = bf Q a x) ∧
      CHT.InE Q w ((1/2 : ℝ) • (x + sig Q F q x)) := by
  have pull (a u : V Q) : bf Q a (sig Q F q u) = bf Q (sig Q F q a) u := by
    simpa only [invol] using iso (sig Q F q a) u
  have hxs : vanishes Q F q d (sig Q F q x) := by
    intro a ha h
    rw [pull]
    apply hx _ (perm a ha)
    simpa only [← pull, sd] using h
  have wx := ws x hx
  have wsx := ws _ hxs
  rw [invol] at wsx
  have fixed : grp Q w (x - sig Q F q x) = x - sig Q F q x := by
    rw [map_sub, wx, wsx]
    abel
  refine ⟨?_, ?_⟩
  · intro a ha
    have he := (hw _).1 fixed a ha.1.1
    change (F16.CoxeterMatrix.geometricForm Q.M a) (_ - _) = 0 at he
    rw [map_sub, sub_eq_zero] at he
    exact he.symm
  · change grp Q w _ = -_
    rw [map_smul, map_add, wx, wsx, ← smul_neg]
    congr 1
    abel

private abbrev active (Q : CoxFactor) (F : Refl) (q d : V Q) : Set (V Q) :=
  {a | a ∈ Dl Q F q ∧ bf Q a d ≠ 0}

private abbrev eig (Q : CoxFactor) (w : Q.G) := LinearMap.ker (grp Q w + LinearMap.id)

private theorem in_eig {w : Q.G} {x : V Q} : x ∈ eig Q w ↔ CHT.InE Q w x := by
  change grp Q w x + x = 0 ↔ grp Q w x = -x
  exact add_eq_zero_iff_eq_neg

private noncomputable def coords (F : Refl) (q d : V Q) (w : Q.G) :
    eig Q w →ₗ[ℝ] (active Q F q d → ℝ) :=
  LinearMap.pi fun a => epsJ F • ((F16.CoxeterMatrix.geometricForm Q.M a.val).comp (eig Q w).subtype)

private theorem coords_apply (F : Refl) (q d : V Q) (w : Q.G) (x : eig Q w)
    (a : active Q F q d) : coords F q d w x a = epsJ F * bf Q a.val x.val := rfl

private theorem coords_inj (hs : DSYS.DSYS_A) {F : Refl} {q d : V Q} {w : Q.G}
    (hw : FRC.Ell Q q w) (hd : CHT.RegE Q q w d) :
    Function.Injective (coords F q d w) := by
  intro u v huv
  let x := u - v
  have hx : coords F q d w x = 0 := by
    funext a
    have h := congrFun huv a
    change epsJ F * bf Q a.val u.val = epsJ F * bf Q a.val v.val at h
    change epsJ F * bf Q a.val (u.val - v.val) = 0
    rw [show bf Q a.val (u.val - v.val) = bf Q a.val u.val - bf Q a.val v.val from
      map_sub (F16.CoxeterMatrix.geometricForm Q.M a.val) u.val v.val, mul_sub, h, sub_self]
  suffices h : x = 0 from sub_eq_zero.mp (show u - v = 0 from h)
  have he := in_eig.mp x.property
  have hzero (a) (ha : a ∈ Dl Q F q) : bf Q a x.val = 0 := by
    by_cases h : bf Q a d = 0
    · exact regular_perp hd ha.1.1 h he
    · have h' := congrFun hx (⟨a,ha,h⟩ : active Q F q d)
      exact (mul_eq_zero.mp (show epsJ F * bf Q a x.val = 0 from h')).resolve_left (eps_ne F)
  have hf := (hw x.val).2 (fun a ha =>
    perp_of_simple hs {q} (xw Q F (mid Q))
      (fun b hb => hzero b ((simple_one F q) ▸ hb)) ((rp_one q).symm ▸ ha))
  change grp Q w x.val = -x.val at he
  rw [hf] at he
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  have h := congrArg (fun t : V Q => t i) he
  change x.val i = -x.val i at h
  change x.val i = 0
  linarith

private theorem realize_coordinates (hs : DSYS.DSYS_D) {F : Refl} {q d : V Q} {w : Q.G}
    (perm : ∀ a ∈ Dl Q F q, sig Q F q a ∈ Dl Q F q)
    (pull : ∀ a x, bf Q a (sig Q F q x) = bf Q (sig Q F q a) x)
    (sc : ∀ x, vanishes Q F q d x →
      (∀ a ∈ Dl Q F q, bf Q a (sig Q F q x) = bf Q a x) ∧
      CHT.InE Q w ((1/2 : ℝ) • (x + sig Q F q x))) :
    Function.Surjective (coords F q d w) ∧
      ∀ a ∈ active Q F q d, sig Q F q a = a := by
  classical
  have lift (f : V Q → ℝ) (hf : ∀ a ∈ Dl Q F q, bf Q a d = 0 → f a = 0) :
      ∃ x, vanishes Q F q d x ∧ ∀ a ∈ Dl Q F q, bf Q a x = f a := by
    obtain ⟨x,_,h⟩ := (hs Q {q} (xw Q F (mid Q))).1 f
    rw [show Smp Q (PS Q (xw Q F (mid Q)) (RP Q {q})) = Dl Q F q from simple_one F q] at h
    exact ⟨x, fun a ha hd => (h a ha).trans (hf a ha hd), h⟩
  constructor
  · intro f
    let v (a : V Q) : ℝ := if h : a ∈ active Q F q d then epsJ F * f ⟨a,h⟩ else 0
    obtain ⟨x,hx,hv⟩ := lift v (fun a ha hz => by simp [v, active, hz])
    obtain ⟨hpair,he⟩ := sc x hx
    refine ⟨⟨_, in_eig.mpr he⟩, ?_⟩
    funext a
    rw [coords_apply]
    change epsJ F * bf Q a.val ((1/2 : ℝ) • (x + sig Q F q x)) = _
    rw [bf_scale, show bf Q a.val (x + sig Q F q x) =
      bf Q a.val x + bf Q a.val (sig Q F q x) from map_add _ _ _, hpair _ a.property.1,
      hv _ a.property.1, show v a.val = epsJ F * f a from dite_eq_left a.property]
    linear_combination (f a) * eps_sq F
  · intro a ha
    obtain ⟨x,hx,hv⟩ := lift (fun b => if b = a then 1 else 0) (by
      intro b hb hz
      have h : b ≠ a := fun he => ha.2 (he ▸ hz)
      simp [h])
    have hh := (sc x hx).1 a ha.1
    rw [pull, hv _ (perm _ ha.1), hv _ ha.1, ite_eq_left rfl] at hh
    by_contra hn
    simp [hn] at hh

private theorem chamber_of_coords (hs : DSYS.DSYS_A) {F : Refl} {q d : V Q} {w : Q.G}
    (hd : CHT.RegE Q q w d) (hdom : ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a d)
    (x : eig Q w) (hx : ∀ a, 0 ≤ coords F q d w x a) : x.val ∈ CHT.ChE Q q w d := by
  have he := in_eig.mp x.property
  refine ⟨he, ?_⟩
  intro g hg hp
  let y := xw Q F (mid Q)
  have nonneg (v : V Q) (h : ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a v)
      (b : V Q) (hb : b ∈ PS Q y (RP Q {q})) : 0 ≤ epsJ F * bf Q b v := by
    rw [← bf_scale]
    apply positive_of_simple hs {q} y _ hb
    intro a ha
    rw [bf_scale]
    exact h _ ((simple_one F q) ▸ ha)
  have hdx (a : V Q) (ha : a ∈ Dl Q F q) : 0 ≤ epsJ F * bf Q a x.val := by
    by_cases h : bf Q a d = 0
    · rw [regular_perp hd ha.1.1 h he, mul_zero]
    · exact hx ⟨a,ha,h⟩
  have hpairs (a : V Q) (ha : a ∈ PS Q y (RP Q {q})) : 0 ≤ bf Q a d * bf Q a x.val := by
    have h := mul_nonneg (nonneg d hdom a ha) (nonneg x.val hdx a ha)
    rwa [show epsJ F * bf Q a d * (epsJ F * bf Q a x.val) =
        (epsJ F * epsJ F) * (bf Q a d * bf Q a x.val) by ring, eps_sq, one_mul] at h
  have hh : 0 ≤ bf Q g d * bf Q g x.val := by
    rcases oriented y ((rp_one q).symm ▸ hg) with h | h
    · exact hpairs _ h
    · simpa [bf] using hpairs _ h
  exact nonneg_of_mul_nonneg_right hh hp

private theorem orthant_axes {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (v : Fin k → A → ℝ)
    (hk : Fintype.card (Fin k) ≤ Fintype.card A)
    (hpos : ∀ i a, 0 ≤ v i a)
    (hgen : ∀ a : A, ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧
      ∀ b, (if b = a then (1 : ℝ) else 0) = ∑ i, t i * v i b) :
    ∃ e : Fin k ≃ A, ∀ i b, v i b ≠ 0 ↔ b = e i := by
  classical
  have ex (a : A) : ∃ i, 0 < v i a ∧ ∀ b, b ≠ a → v i b = 0 := by
    obtain ⟨t,ht,htv⟩ := hgen a
    have hone := htv a
    rw [ite_eq_left rfl] at hone
    have hex : ∃ i, 0 < t i * v i a := by
      by_contra! h
      have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      linarith
    obtain ⟨i,hi⟩ := hex
    have hti : t i ≠ 0 := fun h => by simp [h] at hi
    refine ⟨i, lt_of_le_of_ne (hpos i a) (fun h => by simp [← h] at hi), ?_⟩
    intro b hb
    have hzero := htv b
    rw [ite_eq_right hb] at hzero
    have hle : t i * v i b ≤ ∑ j, t j * v j b :=
      Finset.single_le_sum (fun j _ => mul_nonneg (ht j) (hpos j b)) (Finset.mem_univ i)
    exact (mul_eq_zero.mp (le_antisymm (hle.trans hzero.ge) (mul_nonneg (ht i) (hpos i b)))).resolve_left hti
  choose pick hval hvan using ex
  have hinj : Function.Injective pick := by
    intro a b hab
    by_contra hn
    have h := hvan b a hn
    rw [← hab] at h
    exact (hval a).ne' h
  let e := Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card pick).2
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) hk⟩)
  refine ⟨e.symm, ?_⟩
  intro i b
  obtain ⟨a,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  change v (pick a) b ≠ 0 ↔ b = a
  constructor
  · exact fun h => Classical.byContradiction (fun hn => h (hvan a b hn))
  · intro hb
    subst b
    exact (hval a).ne'

private theorem ray_types {F : Refl} {q d : V Q} {w : Q.G} [Fintype (active Q F q d)]
    (hd : CHT.RegE Q q w d)
    (ch : ∀ x ∈ CHT.ChE Q q w d, x ∈ RSD.Dq Q F q)
    (hdom : ∀ v ∈ RSD.Dq Q F q, ∀ a ∈ Dl Q F q, 0 ≤ epsJ F * bf Q a v)
    (star : ∀ x, CHT.InE Q w x → sig Q F q x = x)
    (surj : Function.Surjective (coords F q d w))
    (admitCoords : ∀ x : eig Q w, (∀ a, 0 ≤ coords F q d w x a) → x.val ∈ CHT.ChE Q q w d)
    (dimE : Module.finrank ℝ (eig Q w) = Fintype.card (active Q F q d))
    {k : ℕ} {r : Fin k → V Q} (hr : CHT.IsRays Q q w d k r) :
    ∃ e : Fin k → V Q, Function.Injective e ∧ Set.range e = active Q F q d ∧
      ∀ i, r i ∈ RSD.Dq Q F q ∧ sig Q F q (r i) = r i ∧
        ∀ b ∈ Dl Q F q, bf Q b (r i) ≠ 0 ↔ b = e i := by
  classical
  have raymem (i : Fin k) : r i ∈ CHT.ChE Q q w d := by
    rw [hr.2]
    exact ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h], by simp⟩
  let u (i : Fin k) : eig Q w := ⟨r i, in_eig.mpr (raymem i).1⟩
  have hli : LinearIndependent ℝ u := LinearIndependent.of_comp (eig Q w).subtype hr.1
  let v (i : Fin k) := coords F q d w (u i)
  obtain ⟨e,he⟩ := orthant_axes v (hli.fintype_card_le_finrank.trans_eq dimE)
    (fun i a => hdom _ (ch _ (raymem i)) _ a.property.1) (by
      intro a
      let f (b : active Q F q d) : ℝ := if b = a then 1 else 0
      obtain ⟨x,hx⟩ := surj f
      have hxc := admitCoords x (fun b => by rw [hx]; dsimp [f]; split <;> norm_num)
      rw [hr.2] at hxc
      obtain ⟨t,ht,hsum⟩ := hxc
      have hxu : x = ∑ i, t i • u i := by
        apply Subtype.ext
        simpa [u] using hsum
      refine ⟨t,ht,fun b => ?_⟩
      change f b = _
      rw [← hx, hxu, map_sum]
      simp [v, Finset.sum_apply])
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hb
      exact ⟨e.symm ⟨b,hb⟩, congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)⟩
  · intro i
    refine ⟨ch _ (raymem i), star _ (raymem i).1, ?_⟩
    intro b hb
    by_cases h : bf Q b d = 0
    · have hn := regular_perp hd hb.1.1 h (raymem i).1
      have hne : b ≠ (e i).val := fun hh => (e i).property.2 (hh ▸ h)
      simp [hn,hne]
    · let a : active Q F q d := ⟨b,hb,h⟩
      have hh := he i a
      change epsJ F * bf Q b (r i) ≠ 0 ↔ a = e i at hh
      simpa only [ne_eq, mul_eq_zero, eps_ne, false_or, Subtype.ext_iff] using hh

private theorem chamber_theorem (hs : DSYS.UNIT_DSYS) (hm : DMID.DMID_A) : DCHD.DCHD_A := by
  classical
  intro Q F q w hq hw d hd ch
  obtain ⟨_,_,invol,iso,groupStar,perm,_,dq⟩ := hm Q F q hq
  have hdom (x : V Q) (hx : x ∈ RSD.Dq Q F q) := ((dq x).1 hx).2
  have dch : d ∈ CHT.ChE Q q w d := ⟨hd.1, fun _ _ h => h.le⟩
  have dom := hdom d (ch d dch)
  obtain ⟨sd,z,zfix,factor⟩ := chamber_factor hs hw hd dom invol iso groupStar perm
  have ws (x : V Q) (hx : vanishes Q F q d x) : grp Q w x = -sig Q F q x := by
    simpa only [zfix x hx] using factor x
  have sc := fun x (hx : vanishes Q F q d x) =>
    star_coordinates hw invol iso perm sd ws hx
  have pull (a x : V Q) : bf Q a (sig Q F q x) = bf Q (sig Q F q a) x := by
    simpa only [invol] using iso (sig Q F q a) x
  obtain ⟨surj,rootStar⟩ := realize_coordinates hs.2.2.2.1 perm pull sc
  have eStar (x : V Q) (he : CHT.InE Q w x) : sig Q F q x = x := by
    have h := ws x (fun b hb hbd => regular_perp hd hb.1.1 hbd he)
    rw [he, neg_inj] at h
    exact h.symm
  have hfinite : (active Q F q d).Finite := by
    obtain ⟨g,I,hI,_⟩ := hs.1 Q {q} (xw Q F (mid Q))
    apply Set.Finite.subset (I.finite_toSet.image (fun i => grp Q g (simpleRoot i)))
    intro a ha
    rw [← hI, rp_one]
    exact ha.1
  let := hfinite.fintype
  let e := LinearEquiv.ofBijective (coords F q d w) ⟨coords_inj hs.1 hw hd,surj⟩
  have dimE : Module.finrank ℝ (eig Q w) = Fintype.card (active Q F q d) :=
    e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ..)
  refine ⟨fun a ha h => rootStar a ⟨ha,h⟩, ?_, ?_, ?_, z,zfix,factor⟩
  · intro k r hr
    exact ray_types hd ch hdom eStar surj (fun x => chamber_of_coords hs.1 hd dom x) dimE hr
  · exact dimE.trans (Nat.card_eq_fintype_card.symm)
  · rw [← simple_face hs.2.1 dom]
    exact congrArg (fun R => Smp Q (PS Q (xw Q F (mid Q)) R)) (face_roots F hw hd)

end

end HXDCHDAux

theorem DCHD.unitProof_DCHD : DCHD.UNIT_DCHD := by
  intro _ hs hm
  exact HXDCHDAux.chamber_theorem hs hm

namespace HXDALTAux

open F1 F16 F18 HXRF RSIDE DIMC

open F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : Refl)

local notation "V" => Q.B →₀ ℝ

private theorem roots_finite (A : Set V) (h : A ⊆ roots Q.cs) : A.Finite :=
  (U09pAux.allRoots Q).finite_toSet.subset (fun _ ha => (U09pAux.mem_allRoots Q).mpr (h ha))

private theorem reflect_pair {A : Set V} (hR : A ⊆ roots Q.cs)
    (ho : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0) {a : V} (ha : a ∈ A) (z : V) :
    bf Q a (sA Q A z) = -bf Q a z := by
  classical
  let hfin := roots_finite Q A hR
  have norm : bf Q a a = 1 := HXRF.LD3BAux.unit_root_norm Q (hR ha)
  unfold sA bf
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sub, map_sum, Finset.sum_eq_single a]
  · change bf Q a z - (F16.CoxeterMatrix.geometricForm Q.M a) ((2 * bf Q a z) • a) = _
    rw [map_smul]
    change bf Q a z - (2 * bf Q a z) * bf Q a a = -bf Q a z
    rw [norm]
    ring
  · intro b hb hba
    rw [map_smul]
    change (2 * bf Q b z) * bf Q a b = 0
    rw [ho a ha b (hfin.mem_toFinset.mp hb) hba.symm, mul_zero]
  · exact fun hn => (hn (hfin.mem_toFinset.mpr ha)).elim

private theorem reflect_twice {A : Set V} (hR : A ⊆ roots Q.cs)
    (ho : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0) (z : V) :
    sA Q A (sA Q A z) = z := by
  classical
  let hfin := roots_finite Q A hR
  have formula (x : V) : sA Q A x = x - ∑ a ∈ hfin.toFinset, (2 * bf Q a x) • a := by
    unfold sA
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [formula (sA Q A z)]
  have eq : (∑ a ∈ hfin.toFinset, (2 * bf Q a (sA Q A z)) • a) =
      -(∑ a ∈ hfin.toFinset, (2 * bf Q a z) • a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [reflect_pair Q hR ho (hfin.mem_toFinset.mp ha)]
    simp
  rw [eq, formula]
  abel

private theorem reflect_neg {A : Set V} (hR : A ⊆ roots Q.cs) (z : V) :
    sA Q A (-z) = -sA Q A z := by
  classical
  unfold sA
  simp only [finsum_mem_eq_finite_toFinset_sum _ (roots_finite Q A hR), bf, map_neg, mul_neg,
    neg_smul, Finset.sum_neg_distrib]
  abel

private theorem class_negates {v : V} (hc : v ∈ FRC.C0v Q F) : grp Q (cJ Q F) v = -v := by
  classical
  obtain ⟨u, _, hu, rfl⟩ := hc
  unfold cJ
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : InJ Q F i
  · rw [map_smul, U01Aux.grp_prod_simpleRoot_same_colour Q _ ((HXU06.U06dAux.colorJ Q F i).mp hi)]
    simp
  · simp [hu i hi]

private theorem middle_perp (hm : DMID.DMID_A) {q v : V} (hq : FRC.QJ0 Q F q)
    (hc : v ∈ FRC.C0v Q F) (hd : v ∈ RSD.Dq Q F q) :
    ∀ a ∈ MidA Q F q, bf Q a v = 0 := by
  obtain ⟨hsub, ho, hi, hiso, _, hdl, _, hch⟩ := hm Q F q hq
  have hr : MidA Q F q ⊆ roots Q.cs := fun _ ha => (hsub ha).1.1.1
  have hpos := ((hch v).mp hd).2
  have he : sig Q F q v = sA Q (MidA Q F q) v := by
    simp [sig, class_negates Q F hc, reflect_neg Q hr]
  intro a ha
  have h₁ := hpos a (hsub ha)
  have h₂ := hpos _ (hdl a (hsub ha))
  have eq := hiso (sig Q F q a) v
  rw [hi, he, reflect_pair Q hr ho ha] at eq
  cases F <;> simp only [epsJ, neg_one_mul, one_mul] at h₁ h₂ <;> linarith

private theorem pos_not_neg {r : V} (hp : IsPosRoot Q r) (hn : IsNegRoot Q r) : False := by
  apply root_ne_zero' Q hp.1
  ext i
  exact le_antisymm (hn.2 i) (hp.2 i)

private theorem root_sign {r : V} (hr : r ∈ roots Q.cs) : IsPosRoot Q r ∨ IsNegRoot Q r := by
  rcases LD3BAux.U09b2Aux.sign_root Q hr with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨hr, h⟩

private theorem neg_positive {r : V} (h : IsNegRoot Q r) : IsPosRoot Q (-r) :=
  ⟨(F8.neg_mem_roots_iff Q.cs _).2 h.1, fun i => neg_nonneg.mpr (h.2 i)⟩

private theorem neg_negative {r : V} (h : IsPosRoot Q r) : IsNegRoot Q (-r) :=
  ⟨(F8.neg_mem_roots_iff Q.cs _).2 h.1, fun i => neg_nonpos.mpr (h.2 i)⟩

private theorem no_inv_zero (r : V) : ¬ InInv Q (xw Q F 0) r := by
  rintro ⟨hp, hn⟩
  apply pos_not_neg Q hp
  simpa [xw, alt, grp] using hn

private theorem first_inversion {k : ℕ} {r : V} (h : InInv Q (xw Q F k) r) :
    ∃ s, 1 ≤ s ∧ s ≤ k ∧ InInv Q (xw Q F s) r ∧ ¬ InInv Q (xw Q F (s-1)) r := by
  classical
  have hex : ∃ s, InInv Q (xw Q F s) r := ⟨k,h⟩
  let s := Nat.find hex
  have hs : InInv Q (xw Q F s) r := Nat.find_spec hex
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun e => no_inv_zero Q F r (e ▸ hs)
  exact ⟨s, hs0, Nat.find_min' hex h, hs, Nat.find_min hex (show s-1 < s by omega)⟩

private noncomputable def sys (X : Set V) (k : ℕ) := Smp Q (PS Q (xw Q F k) (RP Q X))

private noncomputable def crossed (X : Set V) (k : ℕ) : Set V :=
  {a | a ∈ PS Q (xw Q F k) (RP Q X) ∧ IsNegRoot Q (grp Q (xw Q F (k+1))⁻¹ a)}

private theorem cross_iff (hs : SLC.SLC_A) {X : Set V} {k : ℕ} (hk : k+1 ≤ Q.chi.order) (a : V) :
    a ∈ crossed Q F X k ↔ a ∈ RP Q X ∧ InInv Q (xw Q F (k+1)) a ∧ ¬ InInv Q (xw Q F k) a := by
  constructor
  · rintro ⟨⟨hr, hold⟩, hnext⟩
    have hp : IsPosRoot Q a := by
      rcases root_sign Q hr.1 with h | hn
      · exact h
      have hin : InInv Q (xw Q F k) (-a) :=
        ⟨neg_positive Q hn, by rw [map_neg]; exact neg_negative Q hold⟩
      have h' := (hs Q F).1 k (k+1) (-a) (by omega) hk hin
      exact (pos_not_neg Q (neg_positive Q hnext) (by simpa only [map_neg] using h'.2)).elim
    exact ⟨hr, ⟨hp,hnext⟩, fun h => pos_not_neg Q hold h.2⟩
  · rintro ⟨hr,⟨hp,hn⟩,hold⟩
    refine ⟨⟨hr, ?_⟩, hn⟩
    exact (root_sign Q (geometricRepresentation_mem_roots Q.cs _ hr.1)).resolve_right
      (fun h => hold ⟨hp,h⟩)

private theorem cross_step (hs : SLC.SLC_A) (hd : DSYS.DSYS_C) (hE : DEFM.UNIT_DEFM)
    {X : Set V} {k : ℕ} (hk : k+1 ≤ Q.chi.order) (hord : ORd Q F (sys Q F X k)) :
    ORd Q F (sys Q F X (k+1)) ∧
    ∀ p ∈ crossed Q F X k, ∀ y ∈ sys Q F X (k+1), y ≠ -p → EF Q F y (-p) = 0 := by
  classical
  obtain ⟨hbil, _, _, hly, hsrc, _⟩ := hE
  let A := crossed Q F X k
  let Y := sys Q F X k
  have later {a r : V} (ha : a ∈ A) (hr : IsPosRoot Q r) (hne : a ≠ r)
      (hn : ¬ InInv Q (xw Q F k) r) : 0 ≤ EF Q F a r ∧ EF Q F r a ≤ 0 := by
    obtain ⟨_, hp, hprev⟩ := (cross_iff Q F hs hk a).1 ha
    exact hly Q F (k+1) a r (by omega) hk hr hne hp (by simpa using hprev) (by simpa using hn)
  have ho : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0 := by
    intro a ha b hb hab
    obtain ⟨_, pa, na⟩ := (cross_iff Q F hs hk a).1 ha
    obtain ⟨_, pb, nb⟩ := (cross_iff Q F hs hk b).1 hb
    have h₁ := later ha pb.1 hab nb
    have h₂ := later hb pa.1 hab.symm na
    linarith [h₁.1, h₁.2, h₂.1, h₂.2, (hbil Q F).2.2.2 a b]
  obtain ⟨hsub, himg⟩ := hd Q X (xw Q F k) (xw Q F (k+1)) A rfl ho
  have hsource : ∀ a ∈ A, ∀ y ∈ Y, y ≠ a → EF Q F a y = 0 := by
    intro a ha y hy hya
    have htop := (hord a (hsub ha) y hy hya.symm).1
    apply le_antisymm htop
    rcases root_sign Q hy.1.1.1 with hp | hn
    · exact (later ha hp hya.symm fun h => pos_not_neg Q hy.1.2 h.2).1
    · have hyinv : InInv Q (xw Q F k) (-y) :=
        ⟨neg_positive Q hn, by rw [map_neg]; exact neg_negative Q hy.1.2⟩
      obtain ⟨s, hs1, hsk, hyfirst, hyp⟩ := first_inversion Q F hyinv
      obtain ⟨_, hpa, hna⟩ := (cross_iff Q F hs hk a).1 ha
      have hne : -y ≠ a := fun e => hna (e ▸ hyinv)
      have hnprev : ¬ InInv Q (xw Q F (s-1)) a := fun h =>
        hna ((hs Q F).1 (s-1) k a (by omega) (by omega) h)
      have hle := (hly Q F s (-y) a hs1 (by omega) hpa.1 hne hyfirst hyp hnprev).2
      have hneg := ((hbil Q F).2.2.1 (-1) a y).2
      rw [neg_one_smul, neg_one_mul] at hneg
      linarith
  have out := hsrc Q F Y A (fun _ hy => hy.1.1.1) hsub ho hord hsource
  change Smp Q (PS Q (xw Q F (k+1)) (RP Q X)) = sA Q A '' Y at himg
  change ORd Q F (Smp Q (PS Q (xw Q F (k+1)) (RP Q X))) ∧
    ∀ p ∈ A, ∀ y ∈ Smp Q (PS Q (xw Q F (k+1)) (RP Q X)), y ≠ -p → EF Q F y (-p) = 0
  rw [himg]
  exact ⟨out.1, out.2.1⟩

private theorem chamber_orientation (hs : SLC.SLC_A) (hd : DSYS.DSYS_C) (hE : DEFM.UNIT_DEFM)
    {X : Set V} (hzero : ORd Q F (sys Q F X 0)) (k : ℕ) (hk : k ≤ Q.chi.order) :
    ORd Q F (sys Q F X k) := by
  induction k with
  | zero => exact hzero
  | succ k ih => exact (cross_step Q F hs hd hE hk (ih (by omega))).1

private theorem alternation (hm : DMID.DMID_A) (hE : DEFM.UNIT_DEFM) {q v : V}
    (hq : FRC.QJ0 Q F q) (hv : ∀ a ∈ MidA Q F q, bf Q a v = 0)
    (ho : ORd Q F {a | a ∈ Dl Q F q ∧ bf Q a v = 0})
    (hsink : ∀ a ∈ MidA Q F q, ∀ y ∈ Dl Q F q, bf Q y v = 0 → y ≠ a → EF Q F y a = 0)
    {x y : V} (hx : x ∈ Dl Q F q) (hy : y ∈ Dl Q F q) (hxv : bf Q x v = 0) (hyv : bf Q y v = 0)
    (hfx : sig Q F q x = x) (hfy : sig Q F q y = y) (hj : Jn Q x y) :
    x ∈ MidA Q F q ↔ y ∉ MidA Q F q := by
  let A := MidA Q F q
  let X : Set V := {a | a ∈ Dl Q F q ∧ bf Q a v = 0}
  obtain ⟨hsub, horth, _⟩ := hm Q F q hq
  have hr : A ⊆ roots Q.cs := fun _ h => (hsub h).1.1.1
  constructor
  · intro h₁ h₂
    exact hj.2 (horth x h₁ y h₂ hj.1)
  · intro hyout
    by_contra hxout
    have hrX : X ⊆ roots Q.cs := fun _ h => h.1.1.1.1
    have heq := (hE.2.2.2.2.2 Q F X A hrX (fun a ha => ⟨hsub ha, hv a ha⟩) horth ho
      (fun a ha y hy => hsink a ha y hy.1 hy.2)).2.2 x ⟨⟨hx,hxv⟩,hxout⟩ y ⟨⟨hy,hyv⟩,hyout⟩
    have fix (z : V) (hz : sig Q F q z = z) : sA Q A z = -grp Q (cJ Q F) z := by
      change -(sA Q A (grp Q (cJ Q F) z)) = z at hz
      conv_lhs => rw [← hz]
      rw [reflect_neg Q hr, reflect_twice Q hr horth]
    rw [fix x hfx, fix y hfy] at heq
    have scale (u v : V) : EF Q F (-u) (-v) = EF Q F u v := by
      have h₁ := ((hE.1 Q F).2.2.1 (-1) u (-v)).1
      have h₂ := ((hE.1 Q F).2.2.1 (-1) u v).2
      simp only [neg_one_smul, neg_one_mul] at h₁ h₂
      linarith
    rw [scale, cJ, hE.2.2.1 Q F (HXU06.jcol F)] at heq
    rcases (ho x ⟨hx,hxv⟩ y ⟨hy,hyv⟩ hj.1).2.2 with h | h <;>
      exact hj.2 (by linarith [(hE.1 Q F).2.2.2 x y])

private theorem signed_pair (a v : V) : bf Q a (epsJ F • v) = epsJ F * bf Q a v := by
  simp [bf, smul_eq_mul]

private theorem signed_zero (a v : V) : bf Q a (epsJ F • v) = 0 ↔ bf Q a v = 0 := by
  rw [signed_pair]
  cases F <;> simp [epsJ]

private theorem assemble (hs : SLC.UNIT_SLC) (_ : RSD.RSD_2) (hA : FRC.FRC_A)
    (hB : FRC.FRC_B) (hC : FRC.FRC_C) (hD : DSYS.UNIT_DSYS) (hE : DEFM.UNIT_DEFM)
    (hor : DSOR.DSOR_A) (hm : DMID.DMID_A) : DALT.DALT_A := by
  classical
  intro Q F q w hq hell T hT hr hn t ht v hv
  let L : Set (Q.B →₀ ℝ) := lam Q '' (↑T : Set (Q.B →₀ ℝ))
  let X : Set (Q.B →₀ ℝ) := insert (epsJ F • v) {q}
  have hcell := (hA Q F).2 T hT t ht
  rw [← hv] at hcell
  obtain ⟨hc, cell⟩ := hcell
  have hw : grp Q w v = -v := by
    rw [hv, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    simp [(hr a ha).1]
  have hd : v ∈ RSD.Dq Q F q := by
    by_cases hne : T.Nonempty
    · exact (hC Q F q w hq hell T hT hne hr t ht v hv).1
    · have h0 : v = 0 := by simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hv
      rw [h0]
      apply ((hm Q F q hq).2.2.2.2.2.2.2 0).2
      exact ⟨Submodule.zero_mem _, fun a _ => by simp [bf]⟩
  have hperp := (hB Q F q w hq hell v hc hw T cell).2 hr
  have hmid := middle_perp Q F hm hq hc hd
  have hchar (a : Q.B →₀ ℝ) :
      a ∈ RP Q X ↔ a ∈ RSD.PhiG Q q ∧ bf Q a v = 0 := by
    simp only [X, RP, RSD.PhiG, Set.mem_ofPred_eq, Set.forall_mem_insert,
      Set.forall_mem_singleton, signed_zero]
    tauto
  have hrootEq : RP Q X = RP Q (insert q L) := by
    ext a
    rw [hchar]
    constructor
    · rintro ⟨hag,hav⟩
      refine ⟨hag.1, ?_⟩
      rw [Set.forall_mem_insert]
      exact ⟨hag.2, fun _ ⟨b,hb,e⟩ => e ▸ hperp a hag hav b hb⟩
    · rintro ⟨hroot,hpair⟩
      have hz (b) (hb : b ∈ T) : bf Q a (lam Q b) = 0 :=
        hpair _ (Set.mem_insert_of_mem _ ⟨b,hb,rfl⟩)
      refine ⟨⟨hroot, hpair _ (Set.mem_insert _ _)⟩, ?_⟩
      obtain ⟨_, u, _, eq⟩ := cell
      rw [eq]
      unfold bf
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro b hb
      simp only [map_smul, smul_eq_mul]
      change u b * bf Q a (lam Q b) = 0
      rw [hz b hb, mul_zero]
  have hinit : ORd Q F (sys Q F X 0) := by
    have hface := hD.2.1 Q L 1 q (by
      intro a ha
      apply le_of_not_gt
      intro hneg
      have hp : IsPosRoot Q a := by
        have hz := ha.1.2
        simpa [grp] using hz
      apply hn a ⟨hp, hneg⟩
      exact fun b hb => ha.1.1.2 _ ⟨b,hb,rfl⟩)
    have hsubset : sys Q F X 0 ⊆ Smp Q (PS Q 1 (RP Q L)) := by
      change Smp Q (PS Q 1 (RP Q X)) ⊆ _
      rw [hrootEq, hface]
      exact fun _ ha => ha.1
    exact fun a ha b hb => hor Q F T hT.1 a (hsubset ha) b (hsubset hb)
  have hsingle : RP Q {q} = RSD.PhiG Q q := by
    ext a
    simp [RP,RSD.PhiG]
  have hch := ((hm Q F q hq).2.2.2.2.2.2.2 v).1 hd
  have hmidsys : sys Q F X (mid Q) = {a | a ∈ Dl Q F q ∧ bf Q a v = 0} := by
    have he := hD.2.1 Q {q} (xw Q F (mid Q)) (epsJ F • v) (by
      rw [hsingle]
      intro a ha
      rw [signed_pair]
      exact hch.2 a ha)
    simpa only [sys, X, hsingle, Dl, signed_zero] using he
  have bound : mid Q ≤ Q.chi.order := Nat.div_le_self _ _
  have hord := chamber_orientation Q F hs.1 hD.2.2.1 hE hinit (mid Q) bound
  rw [hmidsys] at hord
  have hsink : ∀ a ∈ MidA Q F q, ∀ y ∈ Dl Q F q, bf Q y v = 0 → y ≠ a → EF Q F y a = 0 := by
    intro a ha y hy hyv hya
    have ha' : -a ∈ RSD.PhiG Q q ∧ InInv Q (xw Q F (mid Q)) (-a) ∧
        ¬ InInv Q (xw Q F (Q.chi.order-1-mid Q)) (-a) := ha
    have hlt : Q.chi.order-1-mid Q < mid Q := by
      by_contra! h
      exact ha'.2.2 ((hs.1 Q F).1 _ _ _ h (by omega) ha'.2.1)
    let k := mid Q - 1
    have hk : k+1 = mid Q := by dsimp [k]; omega
    have hprev : Q.chi.order-1-mid Q = k := by
      change Q.chi.order - 1 - Q.chi.order / 2 = Q.chi.order / 2 - 1
      change Q.chi.order - 1 - Q.chi.order / 2 < Q.chi.order / 2 at hlt
      omega
    have hneg : bf Q (-a) v = 0 := by
      have hz := hmid a ha
      simpa only [bf, map_neg, LinearMap.neg_apply, neg_eq_zero] using hz
    have hp : -a ∈ crossed Q F X k := by
      apply (cross_iff Q F hs.1 (by omega : k+1 ≤ Q.chi.order) (-a)).2
      refine ⟨(hchar (-a)).2 ⟨ha'.1,hneg⟩, by simpa only [hk] using ha'.2.1, ?_⟩
      simpa only [hprev] using ha'.2.2
    have hy' : y ∈ sys Q F X (k+1) := by rw [hk,hmidsys]; exact ⟨hy,hyv⟩
    have hstep := cross_step Q F hs.1 hD.2.2.1 hE (by omega : k+1 ≤ Q.chi.order)
      (chamber_orientation Q F hs.1 hD.2.2.1 hE hinit k (by omega))
    simpa using hstep.2 (-a) hp y hy' (by simpa using hya)
  exact ⟨hd, hmid, hord, hsink, fun _ hx _ hy hxv hyv hfx hfy hj =>
    alternation Q F hm hE hq hmid hord hsink hx hy hxv hyv hfx hfy hj⟩

end HXDALTAux

theorem DALT.unitProof_DALT : DALT.UNIT_DALT := by
  exact HXDALTAux.assemble

namespace HXDTRCAux

open F1 F16 F18 HXRF HXU06 RSIDE DIMC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical

private theorem rp_singleton (Q : CoxFactor) (q : Q.B →₀ ℝ) :
    RP Q {q} = RSD.PhiG Q q := by
  ext r
  simp [RP, RSD.PhiG]

private theorem colour_coord (Q : CoxFactor) (F : Refl) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (cJ Q F) x i = if InJ Q F i then x i - 2 * bf Q (simpleRoot i) x else x i := by
  classical
  simpa only [cJ, U06rAux.inJ_iff, bf, gf] using
    U06oAux.prod_coordinate_form Q (jcol F) x i

private theorem colour_trace (Q : CoxFactor) (F : Refl) :
    LinearMap.trace ℝ _ (grp Q (cJ Q F)) =
    ((Finset.univ.filter (fun i => ¬ InJ Q F i)).card : ℝ) -
    ((Finset.univ.filter (fun i => InJ Q F i)).card : ℝ) := by
  classical
  let b : Module.Basis Q.B ℝ (Q.B →₀ ℝ) := Finsupp.basisSingleOne
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  have hd (i : Q.B) : (LinearMap.toMatrix b b (grp Q (cJ Q F))) i i =
      (if ¬ InJ Q F i then (1 : ℝ) else 0) - (if InJ Q F i then 1 else 0) := by
    rw [LinearMap.toMatrix_apply]
    change grp Q (cJ Q F) (simpleRoot i) i = _
    rw [colour_coord]
    have hnorm : bf Q (simpleRoot i) (simpleRoot i) = 1 := U01Aux.form_simpleRoot_self Q i
    rw [hnorm]
    by_cases hi : InJ Q F i <;> norm_num [hi, simpleRoot]
  simp only [Matrix.diag_apply, hd, Finset.sum_sub_distrib]
  simp only [Finset.sum_boole]

private noncomputable def evalDl (Q : CoxFactor) (F : Refl) (q : Q.B →₀ ℝ) :
    (Q.B →₀ ℝ) →ₗ[ℝ] (Dl Q F q → ℝ) :=
  LinearMap.pi fun a => F16.CoxeterMatrix.geometricForm Q.M a.val

private theorem evalDl_surjective (hs : DSYS.DSYS_D) (Q : CoxFactor) (F : Refl) (q : Q.B →₀ ℝ) :
    Function.Surjective (evalDl Q F q) := by
  classical
  intro f
  let c (x : Q.B →₀ ℝ) := if hx : x ∈ Dl Q F q then f ⟨x, hx⟩ else 0
  have h := (hs Q {q} (xw Q F (mid Q))).1 c
  rw [rp_singleton] at h
  obtain ⟨u, _, hu⟩ := h
  exact ⟨u, funext fun a => (hu a a.property).trans (by simp [c])⟩

private theorem dl_data (hs : DSYS.DSYS_A) (Q : CoxFactor) (F : Refl) (q : Q.B →₀ ℝ) :
    (Dl Q F q).Finite ∧ ∀ x, evalDl Q F q x = 0 ↔ ∀ r ∈ RSD.PhiG Q q, bf Q r x = 0 := by
  classical
  let y := xw Q F (mid Q)
  obtain ⟨g, I, hg, hpos⟩ := hs Q {q} y
  rw [rp_singleton] at hg hpos
  change Dl Q F q = _ at hg
  refine ⟨by rw [hg]; exact I.finite_toSet.image _, ?_⟩
  intro x
  constructor
  · intro hx
    have hp (r) (hr : r ∈ PS Q y (RSD.PhiG Q q)) : bf Q r x = 0 := by
      obtain ⟨c, _, hc⟩ := hpos r hr
      rw [hc]
      change (F16.CoxeterMatrix.geometricForm Q.M).flip x _ = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hmem : grp Q g (simpleRoot i) ∈ Dl Q F q := by
        rw [hg]
        exact ⟨i, hi, rfl⟩
      have hz := congrFun hx ⟨_, hmem⟩
      change bf Q (grp Q g (simpleRoot i)) x = 0 at hz
      rw [map_smul]
      change c i * bf Q (grp Q g (simpleRoot i)) x = 0
      rw [hz, mul_zero]
    intro r hr
    have hroot := U07Aux.root_action Q y⁻¹ r hr.1
    rcases U07Aux.root_sign Q _ hroot with h | h
    · exact hp r ⟨hr, hroot, h⟩
    · have hn : -r ∈ RSD.PhiG Q q :=
        ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr.1, by
          change (F16.CoxeterMatrix.geometricForm Q.M).flip q (-r) = 0
          rw [map_neg]; exact neg_eq_zero.mpr hr.2⟩
      have hnr : IsPosRoot Q (grp Q y⁻¹ (-r)) := by
        rw [map_neg]
        exact ⟨(F8.neg_mem_roots_iff Q.cs _).2 hroot, h⟩
      have hneg := hp (-r) ⟨hn, hnr⟩
      change (F16.CoxeterMatrix.geometricForm Q.M).flip x (-r) = 0 at hneg
      rwa [map_neg, neg_eq_zero] at hneg
  · intro h
    exact funext fun a => h a.val a.property.1.1

private theorem colour_fixed (Q : CoxFactor) (F : Refl) (q x : Q.B →₀ ℝ)
    (hq : FRC.QJ0 Q F q) (h : ∀ r ∈ RSD.PhiG Q q, bf Q r x = 0) :
    grp Q (cJ Q F) x = x := by
  classical
  ext i
  rw [colour_coord]
  split_ifs with hi
  · have hr : simpleRoot i ∈ roots Q.cs := ⟨1, i, by simp⟩
    rw [h _ ⟨hr, hq i hi⟩]
    ring
  · rfl

/-- Subtracting the identity makes the action factor through the coordinate map.
Cyclicity of trace then transfers the calculation to its target. -/
private theorem trace_split {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (E : V →ₗ[ℝ] U) (S : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] V)
    (hS : E.comp S = LinearMap.id) (hT : ∀ x, E x = 0 → T x = x) :
    LinearMap.trace ℝ V T = (Module.finrank ℝ (LinearMap.ker E) : ℝ) +
      LinearMap.trace ℝ U ((E.comp T).comp S) := by
  have hs (u : U) : E (S u) = u := LinearMap.congr_fun hS u
  let R := (T - LinearMap.id).comp S
  have hf : R.comp E = T - LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h := hT (x - S (E x)) (by rw [map_sub, hs, sub_self])
    rw [map_sub] at h
    change T (S (E x)) - S (E x) = T x - x
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel
  have hg : E.comp R = (E.comp T).comp S - LinearMap.id := by
    apply LinearMap.ext
    intro x
    change E (T (S x) - S x) = E (T (S x)) - x
    rw [map_sub, hs]
  have ht := LinearMap.trace_comp_comm' E R
  rw [hf, hg, map_sub, map_sub, LinearMap.trace_id, LinearMap.trace_id] at ht
  have hr := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fun u => ⟨S u, hs u⟩), finrank_top] at hr
  have hr' : (Module.finrank ℝ U : ℝ) + Module.finrank ℝ (LinearMap.ker E) = Module.finrank ℝ V := by
    exact_mod_cast hr
  linarith

private theorem reflected_dual (Q : CoxFactor) (A D : Set (Q.B →₀ ℝ))
    (hAD : A ⊆ D) (a u : Q.B →₀ ℝ)
    (hu : ∀ b ∈ D, bf Q b u = if b = a then 1 else 0) :
    sA Q A u = u - (if a ∈ A then (2 : ℝ) • a else 0) := by
  classical
  unfold sA
  rw [finsum_mem_def]
  congr 1
  rw [finsum_eq_single _ a]
  · by_cases ha : a ∈ A
    · simp [Set.indicator, ha, hu a (hAD ha)]
    · simp [Set.indicator, ha]
  · intro x hxa
    by_cases hx : x ∈ A
    · simp [Set.indicator, hx, hu x (hAD hx), hxa]
    · simp [Set.indicator, hx]

private theorem colour_diagonal (hm : DMID.DMID_A) (Q : CoxFactor) (F : Refl) (q : Q.B →₀ ℝ)
    (hq : FRC.QJ0 Q F q) (a u : Q.B →₀ ℝ) (ha : a ∈ Dl Q F q)
    (hu : ∀ b ∈ Dl Q F q, bf Q b u = if b = a then 1 else 0) :
    bf Q a (grp Q (cJ Q F) u) =
      (if sig Q F q a = a ∧ a ∈ MidA Q F q then (1 : ℝ) else 0) -
      (if sig Q F q a = a ∧ a ∉ MidA Q F q then 1 else 0) := by
  classical
  obtain ⟨hAD, hort, _, hiso, _, hD, hA, _⟩ := hm Q F q hq
  have hstar : sig Q F q (grp Q (cJ Q F) u) = -sA Q (MidA Q F q) u := by
    unfold sig cJ
    rw [U07Aux.block_involution]
  have h := hiso a (grp Q (cJ Q F) u)
  rw [hstar, reflected_dual Q _ _ hAD a u hu] at h
  rw [← h]
  have hu' := hu _ (hD a ha)
  change (F16.CoxeterMatrix.geometricForm Q.M (sig Q F q a)) (-(_ - _)) = _
  rw [map_neg, map_sub]
  by_cases hin : a ∈ MidA Q F q
  · rw [ite_eq_left hin, map_smul]
    change -(bf Q (sig Q F q a) u - 2 * bf Q (sig Q F q a) a) = _
    by_cases he : sig Q F q a = a
    · have hr : a ∈ roots Q.cs := ha.1.1.1
      obtain ⟨v, i, hv⟩ := hr
      change grp Q v (simpleRoot i) = a at hv
      have hnorm : bf Q a a = 1 := by
        rw [← hv]
        exact (U07Aux.form_invariant Q v _ _).trans (U01Aux.form_simpleRoot_self Q i)
      rw [hu', ite_eq_left he, he, hnorm]
      norm_num [hin]
    · rw [hu', ite_eq_right he, hort _ (hA a hin) a hin he]
      simp [he]
  · rw [ite_eq_right hin, map_zero]
    change -(bf Q (sig Q F q a) u - 0) = _
    rw [hu']
    by_cases he : sig Q F q a = a <;> simp [he, hin]

private theorem sum_count {V : Type*} (D : Set V) [Fintype D] (p : V → Prop) :
    (∑ a : D, (if p a then (1 : ℝ) else 0)) = ({x | x ∈ D ∧ p x}.ncard : ℝ) := by
  classical
  let t := Finset.univ.filter (fun a : D => p a)
  have ht : {x | x ∈ D ∧ p x} = (↑(t.map (Function.Embedding.subtype _)) : Set V) := by
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      exact Finset.mem_map.mpr ⟨⟨x,hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    · rintro hx
      obtain ⟨a, hat, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨a.property, (Finset.mem_filter.mp hat).2⟩
  rw [ht, Set.ncard_coe_finset, Finset.card_map]
  exact Finset.sum_boole (fun a : D => p a.val) Finset.univ

private theorem root_trace (ds : DSYS.UNIT_DSYS) (hm : DMID.DMID_A) (Q : CoxFactor) (F : Refl)
    (q : Q.B →₀ ℝ) (w : Q.G) (hq : FRC.QJ0 Q F q) (hw : FRC.Ell Q q w) :
    LinearMap.trace ℝ _ (grp Q (cJ Q F)) =
      (Module.finrank ℝ (LinearMap.ker (grp Q w - LinearMap.id)) : ℝ) +
      ({a | a ∈ Dl Q F q ∧ sig Q F q a = a ∧ a ∈ MidA Q F q}.ncard : ℝ) -
      ({a | a ∈ Dl Q F q ∧ sig Q F q a = a ∧ a ∉ MidA Q F q}.ncard : ℝ) := by
  classical
  let D := Dl Q F q
  let E := evalDl Q F q
  let T := grp Q (cJ Q F)
  obtain ⟨hfin, hperp⟩ := dl_data ds.1 Q F q
  let : Fintype D := hfin.fintype
  have hsurj := evalDl_surjective ds.2.2.2.1 Q F q
  obtain ⟨S, hS⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hk : LinearMap.ker E = LinearMap.ker (grp Q w - LinearMap.id) := by
    ext x
    change E x = 0 ↔ grp Q w x - x = 0
    rw [sub_eq_zero, hw x]
    exact hperp x
  have hfix (x) (hx : E x = 0) : T x = x := colour_fixed Q F q x hq ((hperp x).mp hx)
  rw [trace_split E S T hS hfix, hk, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ D), Matrix.trace]
  have hd (a : D) : (LinearMap.toMatrix (Pi.basisFun ℝ D) (Pi.basisFun ℝ D) ((E.comp T).comp S)) a a =
      (if sig Q F q a = a ∧ a.val ∈ MidA Q F q then (1 : ℝ) else 0) -
      (if sig Q F q a = a ∧ a.val ∉ MidA Q F q then 1 else 0) := by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    apply colour_diagonal hm Q F q hq a _ a.property
    intro b hb
    let b' : D := ⟨b, hb⟩
    have h := congrFun (LinearMap.congr_fun hS ((Pi.basisFun ℝ D) a)) b'
    change bf Q b (S ((Pi.basisFun ℝ D) a)) = ((Pi.basisFun ℝ D) a) b' at h
    rw [h, Pi.basisFun_apply]
    by_cases he : b = a.val
    · have hba : b' = a := Subtype.ext he
      simp [hba, he]
    · have hba : b' ≠ a := fun e => he (congrArg Subtype.val e)
      simp [Pi.single_eq_of_ne hba, he]
  rw [← sum_count D (fun a => sig Q F q a = a ∧ a ∈ MidA Q F q),
      ← sum_count D (fun a => sig Q F q a = a ∧ a ∉ MidA Q F q),
      add_sub_assoc, ← Finset.sum_sub_distrib]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, hd]
  split_ifs <;> rfl

end HXDTRCAux

theorem DTRC.unitProof_DTRC : DTRC.UNIT_DTRC := by
  classical
  intro ds hm Q F q w hq hw
  have hc := HXDTRCAux.colour_trace Q F
  have hr := HXDTRCAux.root_trace ds hm Q F q w hq hw
  rw [hc] at hr
  apply Int.cast_injective (α := ℝ)
  push_cast
  linarith

namespace HXDBRFAux

open F1 F16 F18 HXRF DIMC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => Q.B →₀ ℝ

private noncomputable def act (g : Q.G) : V ≃ₗ[ℝ] V :=
  { grp Q g with
    invFun := grp Q g⁻¹
    left_inv := F8.Bridge.geometricRepresentation_inv_apply_apply Q.cs g
    right_inv := grp_inv_apply Q g }

@[simp] private theorem act_apply (g : Q.G) (x : V) : act Q g x = grp Q g x := rfl

@[simp] private theorem inv_act (g : Q.G) (x : V) :
    grp Q g⁻¹ (grp Q g x) = x :=
  F8.Bridge.geometricRepresentation_inv_apply_apply Q.cs g x

private theorem invariant (g : Q.G) (x y : V) :
    bf Q (grp Q g x) (grp Q g y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

private theorem intertwine (u z : Q.G) (x : V) :
    grp Q z (grp Q (vpr Q u z) x) = grp Q u (grp Q z x) := by
  simp only [vpr, U09b2Aux.group_mul, grp_inv_apply]

private theorem ell_base (L : Finset Q.B) (u : Q.G) (hn : IsNF Q L u 1) :
    FRC.Ell Q (eL Q L) u := by
  intro x
  constructor
  · intro hx r hr
    obtain ⟨hr,he⟩ := hr
    have hw := (LD3BAux.el_stabilizer Q L (rootRefl Q.cs r)).mp (by
      rw [U09b2Aux.refl_apply Q r hr, he]
      simp)
    have hf := U03Aux.fix_parabolic Q hn hx _ hw
    rw [U09b2Aux.refl_apply Q r hr, sub_eq_self] at hf
    have hz := (smul_eq_zero.mp hf).resolve_right (root_ne_zero' Q hr)
    linarith
  · intro h
    apply LD4Aux.U04Aux.parabolic_fixes Q L ?_ hn.2.1
    intro i hi
    apply (U09b2Aux.simple_fix Q i x).2
    rw [U09b2Aux.pair_comm]
    apply h
    refine ⟨(F8.Inv.simpleRoot_mem_positiveRoots Q.cs i).1, ?_⟩
    rw [U09b2Aux.pair_comm, eL_pair Q L (U09b2Aux.omega_exists Q), ite_eq_left hi]

/-- Transport normal-form ellipticity from the standard parabolic to its frame. -/
theorem elliptic : DBRF.DBRF_A := by
  intro Q L u z hn x
  rw [← (act Q z).injective.eq_iff, act_apply, act_apply, intertwine]
  rw [ell_base Q L u hn (grp Q z x)]
  have hq : grp Q z (qv Q L z) = eL Q L := grp_inv_apply Q z _
  constructor
  · intro h r hr
    rw [← invariant Q z r x]
    apply h
    exact ⟨F16.Glue.geometricRepresentation_mem_roots Q.cs z hr.1,
      by rw [← hq, invariant]; exact hr.2⟩
  · intro h r hr
    have hk : grp Q z⁻¹ r ∈ RSD.PhiG Q (qv Q L z) :=
      ⟨F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ hr.1,
       (invariant Q z⁻¹ r (eL Q L)).trans hr.2⟩
    exact (LD3AAux.pair_inv Q z r x).symm.trans (h _ hk)

private theorem dim_transport (z : Q.G) (P P' : Submodule ℝ V)
    (h : ∀ x : V, x ∈ P ↔ grp Q z x ∈ P') :
    Module.finrank ℝ P = Module.finrank ℝ P' := by
  apply ((act Q z).ofSubmodules P P' ?_).finrank_eq
  ext y
  obtain ⟨x, rfl⟩ := (act Q z).surjective y
  constructor
  · rintro ⟨t, ht, he⟩
    exact (h x).1 ((act Q z).injective he ▸ ht)
  · intro hx
    exact ⟨x, (h x).2 hx, rfl⟩

private theorem fix_dim (u z : Q.G) :
    Module.finrank ℝ (LinearMap.ker (grp Q (vpr Q u z) - LinearMap.id)) =
    Module.finrank ℝ (LinearMap.ker (grp Q u - LinearMap.id)) := by
  apply dim_transport Q z
  intro x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rw [← (act Q z).injective.eq_iff]
  simp only [act_apply, intertwine]

private theorem neg_dim (u z : Q.G) :
    Module.finrank ℝ (LinearMap.ker (grp Q (vpr Q u z) + LinearMap.id)) =
    Module.finrank ℝ (LinearMap.ker (grp Q u + LinearMap.id)) := by
  apply dim_transport Q z
  intro x
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  rw [← (act Q z).injective.eq_iff]
  simp only [act_apply, intertwine, map_neg]

private theorem comp_map (e : V ≃ V)
    (hj : ∀ x y, Jn Q (e x) (e y) ↔ Jn Q x y)
    {Z C : Set V} (h : IsCompS Q Z C) : IsCompS Q (e '' Z) (e '' C) := by
  obtain ⟨hCZ, hn, hc, hm⟩ := h
  refine ⟨Set.image_mono hCZ, hn.image _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact ⟨y, hc x hx y hy ((hj x y).1 hxy), rfl⟩
  · intro D hd hdn hcl
    have hs : e ⁻¹' D ⊆ C := by
      intro x hx
      exact (e.injective.mem_set_image).1 (hd hx)
    have hp : (e ⁻¹' D).Nonempty := by
      obtain ⟨y, hy⟩ := hdn
      exact ⟨e.symm y, by change e (e.symm y) ∈ D; simpa using hy⟩
    have he := hm (e ⁻¹' D) hs hp (by
      intro x hx y hy hxy
      exact hcl (e x) hx (e y) ⟨y, hy, rfl⟩ ((hj x y).2 hxy))
    rw [← he, e.image_preimage]

private theorem shape_map (e : V ≃ V)
    (hj : ∀ x y, Jn Q (e x) (e y) ↔ Jn Q x y)
    {Z C : Set V} {b : V} (h : OddShape Q Z C b) : OddShape Q (e '' Z) (e '' C) (e b) := by
  obtain ⟨hc, hb, h3, ho⟩ := h
  refine ⟨comp_map Q e hj hc, ⟨b, hb, rfl⟩, ?_, ?_⟩
  · have he : {y | y ∈ e '' C ∧ Jn Q (e b) y} = e '' {y | y ∈ C ∧ Jn Q b y} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hbx⟩
        exact ⟨x, ⟨hx, (hj b x).1 hbx⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hbx⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hj b x).2 hbx⟩
    rw [he, Set.ncard_image_of_injective _ e.injective, h3]
  · intro D hd
    have hj' (x y : V) : Jn Q (e.symm x) (e.symm y) ↔ Jn Q x y := by
      simpa using (hj (e.symm x) (e.symm y)).symm
    have hh := comp_map Q e.symm hj' hd
    rw [Set.image_sdiff e.symm.injective, e.symm_image_image, Set.image_singleton,
      e.symm_apply_apply] at hh
    simpa only [Set.ncard_image_of_injective _ e.symm.injective] using ho _ hh

private theorem joins (g : Q.G) (x y : V) :
    Jn Q (act Q g x) (act Q g y) ↔ Jn Q x y := by
  unfold Jn
  rw [(act Q g).injective.ne_iff, act_apply, act_apply, invariant]

private def occurs (Z : Set V) (w : Q.G) : Prop := ∃ C b, OddAt Q Z C w b

private theorem occurs_conj {Z : Set V} {w : Q.G} (g : Q.G) (h : occurs Q Z w) :
    occurs Q (grp Q g '' Z) (g*w*g⁻¹) := by
  obtain ⟨C, b, hs, v, hv, hw⟩ := h
  refine ⟨grp Q g '' C, grp Q g b, shape_map Q (act Q g).toEquiv (joins Q g) hs,
    g*v*g⁻¹, ?_, ?_⟩
  · intro x hx
    have hh (c : V) (hc : c ∈ C) : bf Q c (grp Q g⁻¹ x) = 0 := by
      rw [← invariant Q g, grp_inv_apply]
      exact hx _ ⟨c, hc, rfl⟩
    simp only [U09b2Aux.group_mul, hv _ hh, grp_inv_apply]
  · rintro _ ⟨c, hc, rfl⟩
    simp only [U09b2Aux.group_mul, inv_act,
      hw _ hc]

/-- Reflection in a simple root preserves the span of each diagram component. -/
private theorem reflection_span {Z C : Set V} {r : V} (hc : IsCompS Q Z C)
    (hrZ : r ∈ Z) (hr : r ∈ roots Q.cs) :
    Submodule.span ℝ (grp Q (rootRefl Q.cs r) '' C) = Submodule.span ℝ C := by
  let e := act Q (rootRefl Q.cs r)
  have hm : (Submodule.span ℝ C).map e.toLinearMap =
      Submodule.span ℝ (grp Q (rootRefl Q.cs r) '' C) := Submodule.map_span _ _
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, hcm, rfl⟩
    rw [U09b2Aux.refl_apply Q r hr]
    by_cases hrc : r ∈ C
    · exact Submodule.sub_mem _ (Submodule.subset_span hcm)
        (Submodule.smul_mem _ _ (Submodule.subset_span hrc))
    · have hz : bf Q r c = 0 := by
        by_contra hn
        apply hrc
        exact hc.2.2.1 c hcm r hrZ ⟨fun h => hrc (h ▸ hcm), by rwa [U09b2Aux.pair_comm]⟩
      simpa [hz] using (Submodule.subset_span (R := ℝ) hcm)
  · rw [← hm, (e.submoduleMap (Submodule.span ℝ C)).finrank_eq]

private theorem occurs_reflection {Z : Set V} {w : Q.G} {r : V}
    (hrZ : r ∈ Z) (hr : r ∈ roots Q.cs) (h : occurs Q Z w) :
    occurs Q (grp Q (rootRefl Q.cs r) '' Z) w := by
  obtain ⟨C, b, hs, v, hv, hw⟩ := h
  let s := rootRefl Q.cs r
  have he := reflection_span Q hs.1 hrZ hr
  refine ⟨grp Q s '' C, grp Q s b, shape_map Q (act Q s).toEquiv (joins Q s) hs, v, ?_, ?_⟩
  · intro x hx
    apply hv
    have hz : Submodule.span ℝ (grp Q s '' C) ≤
        LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M x) := by
      apply Submodule.span_le.mpr
      intro c hc
      exact (U09b2Aux.pair_comm Q x c).trans (hx c hc)
    rw [he] at hz
    intro c hc
    exact (U09b2Aux.pair_comm Q c x).trans (hz (Submodule.subset_span hc))
  · have hz : Submodule.span ℝ C ≤ LinearMap.ker (grp Q w - grp Q v) := by
      apply Submodule.span_le.mpr
      exact fun c hc => sub_eq_zero.mpr (hw c hc)
    rw [← he] at hz
    intro c hc
    exact sub_eq_zero.mp (hz (Submodule.subset_span hc))

private def chamberOdd (X : Set V) (w y : Q.G) := occurs Q (Smp Q (PS Q y (RP Q X))) w

/-- Crossing an ambient chamber wall changes the subsystem basis by at most one reflection. -/
private theorem adjacent (hc : DSYS.DSYS_C) (X : Set V) (w y : Q.G) (i : Q.B) :
    chamberOdd Q X w y → chamberOdd Q X w (y * Q.cs.simple i) := by
  classical
  let A : Set V := {a | a ∈ PS Q y (RP Q X) ∧ IsNegRoot Q (grp Q (y * Q.cs.simple i)⁻¹ a)}
  let r := grp Q y (simpleRoot i)
  have only_wall (a : V) (ha : a ∈ A) : a = r := by
    obtain ⟨⟨_, hp⟩, hn⟩ := ha
    by_contra ne
    have hne : grp Q y⁻¹ a ≠ simpleRoot i := by
      intro e
      exact ne (by simpa only [grp_inv_apply] using congrArg (grp Q y) e)
    have hp' := U09pAux.simple_positive_away Q i hp hne
    change IsNegRoot Q (grp Q (y * Q.cs.simple i)⁻¹ a) at hn
    rw [mul_inv_rev, Q.cs.inv_simple, U09b2Aux.group_mul] at hn
    have hz : grp Q (Q.cs.simple i) (grp Q y⁻¹ a) = 0 := by
      ext k
      exact le_antisymm (hn.2 k) (hp'.2 k)
    exact root_ne_zero' Q hn.1 hz
  have hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0 := by
    intro a ha b hb hn
    exact (hn ((only_wall a ha).trans (only_wall b hb).symm)).elim
  obtain ⟨hsub, hnext⟩ := hc Q X y (y * Q.cs.simple i) A rfl hpair
  unfold chamberOdd
  rw [hnext]
  intro h
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hr : r ∈ A := only_wall a ha ▸ ha
    have eqA : A = {r} := Set.Subset.antisymm
      (fun t ht => Set.mem_singleton_iff.mpr (only_wall t ht)) (Set.singleton_subset_iff.mpr hr)
    have same : sA Q A = grp Q (rootRefl Q.cs r) := by
      funext x
      rw [U09b2Aux.refl_apply Q r hr.1.1.1, eqA]
      simp [sA]
    rw [same]
    exact occurs_reflection Q (hsub hr) hr.1.1.1 h
  · have eqA := Set.not_nonempty_iff_eq_empty.mp hA
    have hid : sA Q (∅ : Set V) = id := by
      funext x
      simp [sA]
    rwa [eqA, hid, Set.image_id]

private theorem chamber_change (hc : DSYS.DSYS_C) (X : Set V) (w y : Q.G) :
    chamberOdd Q X w y ↔ chamberOdd Q X w 1 := by
  apply Q.cs.simple_induction_right (p := fun t => chamberOdd Q X w t ↔ chamberOdd Q X w 1)
  · rfl
  · intro t i ih
    refine Iff.trans ⟨?_, adjacent Q hc X w t i⟩ ih
    simpa only [Q.cs.simple_mul_simple_cancel_right] using adjacent Q hc X w (t * Q.cs.simple i) i

private theorem smp_image (g : Q.G) (P : Set V) :
    Smp Q (grp Q g '' P) = grp Q g '' Smp Q P := by
  let e := act Q g
  let f := (grp Q g).restrictScalars NNReal
  have hi : Function.Injective (grp Q g) := e.injective
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  change (grp Q g a ∈ grp Q g '' P ∧
    grp Q g a ∉ Submodule.span NNReal (grp Q g '' P \ {grp Q g a})) ↔
    grp Q g a ∈ grp Q g '' Smp Q P
  rw [hi.mem_set_image, hi.mem_set_image]
  have hd : grp Q g '' P \ {grp Q g a} = grp Q g '' (P \ {a}) := by
    rw [Set.image_sdiff hi, Set.image_singleton]
  have hm := Submodule.map_span (R := NNReal) f (P \ {a})
  change (Submodule.span NNReal (P \ {a})).map f =
    Submodule.span NNReal (grp Q g '' (P \ {a})) at hm
  rw [hd, ← hm]
  change (a ∈ P ∧ grp Q g a ∉ grp Q g '' (↑(Submodule.span NNReal (P \ {a})) : Set V)) ↔
    (a ∈ P ∧ a ∉ (↑(Submodule.span NNReal (P \ {a})) : Set V))
  rw [hi.mem_set_image]

private def axes (u : Q.G) : Set V := {x | grp Q u x = x ∨ grp Q u x = -x}

private theorem axes_iff (u z : Q.G) (x : V) :
    x ∈ axes Q (vpr Q u z) ↔ grp Q z x ∈ axes Q u := by
  unfold axes
  change (_ = _ ∨ _ = _) ↔ (_ = _ ∨ _ = _)
  constructor
  · rintro (h | h)
    · left
      rw [← intertwine Q u z x, h]
    · right
      rw [← intertwine Q u z x, h, map_neg]
  · rintro (h | h)
    · left
      apply (act Q z).injective
      simpa only [act_apply, intertwine] using h
    · right
      apply (act Q z).injective
      simpa only [act_apply, intertwine, map_neg] using h

private theorem ps_transport (u z y : Q.G) :
    PS Q (z*y) (RP Q (axes Q u)) =
    grp Q z '' PS Q y (RP Q (axes Q (vpr Q u z))) := by
  have hi : Function.Injective (grp Q z) := (act Q z).injective
  ext t
  obtain ⟨r, rfl⟩ := (act Q z).surjective t
  change grp Q z r ∈ PS Q (z*y) (RP Q (axes Q u)) ↔ grp Q z r ∈ grp Q z '' _
  rw [hi.mem_set_image]
  have hpos : grp Q (z*y)⁻¹ (grp Q z r) = grp Q y⁻¹ r := by
    rw [mul_inv_rev, U09b2Aux.group_mul, inv_act]
  unfold PS RP
  change ((_ ∈ roots Q.cs ∧ _) ∧ IsPosRoot Q _ ) ↔ ((_ ∈ roots Q.cs ∧ _) ∧ IsPosRoot Q _)
  rw [hpos]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · constructor
    · intro h
      have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ h
      change grp Q z⁻¹ (grp Q z r) ∈ roots Q.cs at hr
      rwa [inv_act] at hr
    · exact F16.Glue.geometricRepresentation_mem_roots Q.cs z
  · constructor
    · intro h x hx
      exact (invariant Q z r x).symm.trans (h _ ((axes_iff Q u z x).1 hx))
    · intro h t ht
      obtain ⟨x, rfl⟩ := (act Q z).surjective t
      exact (invariant Q z r x).trans (h x ((axes_iff Q u z x).2 ht))

private theorem transport (u z y : Q.G)
    (h : chamberOdd Q (axes Q (vpr Q u z)) (vpr Q u z) y) :
    chamberOdd Q (axes Q u) u (z*y) := by
  unfold chamberOdd
  rw [ps_transport, smp_image]
  have hh := occurs_conj Q z h
  simpa only [vpr, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hh

/-- Both conjugating the element and choosing a new positive system preserve the correction. -/
private theorem correction (hc : DSYS.DSYS_C) (u z y : Q.G) :
    chamberOdd Q (axes Q (vpr Q u z)) (vpr Q u z) y ↔ chamberOdd Q (axes Q u) u 1 := by
  constructor
  · intro h
    exact (chamber_change Q hc _ _ _).1 (transport Q u z y h)
  · intro h
    have he : vpr Q (vpr Q u z) z⁻¹ = u := by unfold vpr; group
    have hh := transport Q (vpr Q u z) z⁻¹ 1 (by rwa [he])
    exact (chamber_change Q hc _ _ y).2 ((chamber_change Q hc _ _ _).1 hh)

theorem branch (hc : DSYS.DSYS_C) (hb : DKIT.DKIT_B) : DBRF.DBRF_B := by
  classical
  intro Q F L u z y hn
  have he := propext (correction Q hc u z y)
  unfold chamberOdd occurs axes at he
  rw [fix_dim, neg_dim, he]
  exact hb Q F L u hn

end HXDBRFAux

theorem DBRF.unitProof_DBRF : DBRF.UNIT_DBRF := by
  intro hs _ hb
  exact ⟨HXDBRFAux.elliptic, HXDBRFAux.branch hs.2.2.1 hb⟩

namespace HXDGRMAux

set_option linter.unusedSimpArgs false

open F1 F16 F18 HXRF DIMC DGRM

open HXRF.LD3AAux.U09b2Aux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem adj_iff (Q : CoxFactor) (i j : Q.B) :
    (Gr Q).Adj i j ↔ j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := by
  rw [Gr, SimpleGraph.fromRel_adj]
  rw [pair_comm Q (simpleRoot j) (simpleRoot i)]
  simp [ne_comm]

theorem neighbors (Q : CoxFactor) (i : Q.B) :
    (Gr Q).neighborSet i = {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0} := by
  ext j
  exact adj_iff Q i j

private theorem positiveRows (Q : CoxFactor) :
    ∃ x : Q.B →₀ ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < bf Q (simpleRoot i) x := by
  classical
  let r : Q.B →₀ ℝ := ∑ j, omegaV Q j
  have row (i : Q.B) : bf Q (simpleRoot i) r = 1 := by
    change (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (∑ j, omegaV Q j) = 1
    rw [map_sum]
    change ∑ j, bf Q (simpleRoot i) (omegaV Q j) = 1
    simp [omega_pair, simpleRoot, Finsupp.single_apply]
  have hr : r ∈ F8.closedChamber Q.M := by
    intro i
    change 0 ≤ bf Q (simpleRoot i) r
    rw [row]
    norm_num
  let w := longest Q.cs Set.univ
  refine ⟨r - grp Q w⁻¹ r, ?_, ?_⟩
  · intro i
    have hw : omegaV Q i ∈ F8.closedChamber Q.M := by
      intro j
      change 0 ≤ bf Q (simpleRoot j) (omegaV Q i)
      rw [omega_pair]
      exact (F8.Inv.simpleRoot_mem_positiveRoots Q.cs j).2 i
    have h := HXRF.LD3BAux.U04Aux.chamber_le Q hw hr w⁻¹
    change bf Q (grp Q w⁻¹ r) (omegaV Q i) ≤ bf Q r (omegaV Q i) at h
    change 0 ≤ r i - (grp Q w⁻¹ r) i
    simpa only [sub_nonneg, omega_pair] using h
  · intro i
    have h := HXRF.LD3AAux.pair_inv Q w⁻¹ (simpleRoot i) r
    rw [inv_inv, show grp Q w (simpleRoot i) = -simpleRoot (opp Q.cs Set.univ i) from
      F9.longest_simpleRoot Q.cs i] at h
    have hneg : bf Q (simpleRoot i) (grp Q w⁻¹ r) = -1 := by
      rw [← h]
      change (F16.CoxeterMatrix.geometricForm Q.M (-simpleRoot _)) r = -1
      rw [map_neg, LinearMap.neg_apply]
      exact congrArg Neg.neg (row _)
    change 0 < (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (r - grp Q w⁻¹ r)
    rw [map_sub]
    change 0 < bf Q (simpleRoot i) r - bf Q (simpleRoot i) (grp Q w⁻¹ r)
    rw [row, hneg]
    norm_num

theorem branchLeaf (Q : CoxFactor) (b : Q.B) (hb : Br Q b)
    (hs : ∀ i j, (Gr Q).Adj i j → bf Q (simpleRoot i) (simpleRoot j) = -1 / 2) :
    ∃ c, (Gr Q).Adj b c ∧ ∀ j, (Gr Q).Adj c j → j = b := by
  classical
  obtain ⟨x,hx,hpos⟩ := positiveRows Q
  have bound (i : Q.B) (S : Finset Q.B) (hS : ∀ j ∈ S, (Gr Q).Adj i j) :
      ∑ j ∈ S, x j < 2 * x i := by
    let f (j : Q.B) := x j * bf Q (simpleRoot i) (simpleRoot j)
    have hi : i ∉ S := fun h => (Gr Q).loopless.irrefl i (hS i h)
    have hsum : 0 < ∑ j, f j := (expand_pair Q (simpleRoot i) x) ▸ hpos i
    have hle : ∑ j, f j ≤ ∑ j ∈ insert i S, f j := by
      apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
      intro j _ hj
      have hne : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self i S)
      apply mul_nonpos_of_nonneg_of_nonpos (hx j)
      by_cases e : bf Q (simpleRoot i) (simpleRoot j) = 0
      · exact e.le
      · rw [hs i j ((adj_iff Q i j).2 ⟨hne,e⟩)]
        norm_num
    have he : ∑ j ∈ S, f j = (∑ j ∈ S, x j) * (-1 / 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => congrArg (fun t => x j * t) (hs i j (hS j hj))
    rw [Finset.sum_insert hi, he] at hle
    have hii : f i = x i := by simp [f, bf, F16.Glue.geometricForm_simpleRoot_self]
    rw [hii] at hle
    linarith
  have hc : ((Gr Q).neighborSet b).ncard = 3 := by rw [neighbors]; exact hb
  obtain ⟨p,q,r,hpq,hpr,hqr,he⟩ := Set.ncard_eq_three.mp hc
  have ha (z : Q.B) : (Gr Q).Adj b z ↔ z = p ∨ z = q ∨ z = r := by
    change z ∈ (Gr Q).neighborSet b ↔ _
    simp [he]
  by_contra! hn
  have step (c : Q.B) (hc : (Gr Q).Adj b c) : 2 * x b < 3 * x c := by
    obtain ⟨j,hj,hjb⟩ := hn c hc
    have h₁ := bound c {b,j} (by simpa using And.intro hc.symm hj)
    have h₂ := bound j {c} (by simpa using hj.symm)
    simp [hjb.symm] at h₁ h₂
    linarith
  have hp := (ha p).2 (by simp)
  have hq := (ha q).2 (by simp)
  have hr := (ha r).2 (by simp)
  have h := bound b {p,q,r} (by simpa using And.intro hp (And.intro hq hr))
  simp [hpq,hpr,hqr] at h
  linarith [step p hp, step q hq, step r hr]

theorem diagram (h : DKIT.DKIT_T) : DGRM_A := by
  intro Q
  obtain ⟨ht,hd,hu,hs⟩ := h Q
  refine ⟨ht, fun i => by rw [neighbors]; exact hd i, hu, ?_⟩
  intro b hb
  have he (i j : Q.B) (ha : (Gr Q).Adj i j) :=
    hs b hb i j ((adj_iff Q i j).1 ha).1.symm ((adj_iff Q i j).1 ha).2
  exact ⟨he, branchLeaf Q b hb he⟩

theorem oddComponentChart (h : DSYS.DSYS_A) (Q : CoxFactor)
    (X : Set (Q.B →₀ ℝ)) (y : Q.G) (C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ)
    (ho : OddShape Q (Smp Q (PS Q y (RP Q X))) C b) :
    ∃ (g : Q.G) (S : Finset Q.B) (t : S),
      C = Set.range (fun i : S => grp Q g (simpleRoot i.val)) ∧
      b = grp Q g (simpleRoot t.val) := by
  classical
  obtain ⟨g,I,hI,_⟩ := h Q X y
  let S := I.filter fun i => grp Q g (simpleRoot i) ∈ C
  have he : C = Set.range (fun i : S => grp Q g (simpleRoot i.val)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := hI ▸ ho.1.1 hx
      exact ⟨⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact (Finset.mem_filter.mp i.property).2
  obtain ⟨t,ht⟩ := he ▸ ho.2.1
  exact ⟨g,S,t,he,ht.symm⟩

theorem conjugateLongest (Q : CoxFactor) (g : Q.G) (S : Finset Q.B)
    (h : ∀ i : S, grp Q (longest Q.cs (S : Set Q.B)) (simpleRoot i.val) = -simpleRoot i.val) :
    let C := Set.range (fun i : S => grp Q g (simpleRoot i.val))
    ∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q v c = -c := by
  let w := longest Q.cs (S : Set Q.B)
  have hw := (U22iAux.Deodhar.longest_spec Q S).1
  refine ⟨g*w*g⁻¹, ?_, ?_⟩
  · intro x hx
    have hh (i : Q.B) (hi : i ∈ S) : grp Q (Q.cs.simple i) (grp Q g⁻¹ x) = grp Q g⁻¹ x := by
      apply (simple_fix Q _ _).2
      rw [pair_comm, ← HXRF.LD3AAux.pair_inv, inv_inv]
      exact hx _ ⟨⟨i,hi⟩,rfl⟩
    have hf := U22lAux.parabolic_fixes Q S hh hw
    rw [U03Aux.grp_mul, U03Aux.grp_mul, hf]
    exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs g x
  · rintro _ ⟨i,rfl⟩
    rw [U03Aux.grp_mul, U03Aux.grp_mul,
      show grp Q g⁻¹ (grp Q g (simpleRoot i.val)) = _ from
        F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g _, h i, map_neg]

/-- On an odd path, all vertices of the colour opposite a chosen endpoint have degree two. -/
theorem oddArmDegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsTree) (col : V → Bool) (hc : ∀ i j, G.Adj i j → col i ≠ col j)
    (hd : ∀ i, G.degree i ≤ 2) (ho : Odd (Fintype.card V))
    (a : V) (ha : G.degree a ≤ 1) (i : V) (hi : col i ≠ col a) : G.degree i = 2 := by
  classical
  let A := Finset.univ.filter (fun j => col j = col a)
  let B := Finset.univ.filter (fun j => col j ≠ col a)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (by simp [A,B])
  have cov : A ∪ B = Finset.univ := by ext j; simp [A,B,Classical.em]
  have hb : G.IsBipartiteWith A B := by
    refine ⟨Finset.disjoint_coe.mpr hdis,?_⟩
    intro x y e
    have diff := hc x y e
    simp only [A,B,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    cases ex : col x <;> cases ey : col y <;> cases ea : col a <;> simp_all
  have hA := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hb
  have hB := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hb
  have total := congrArg Finset.card cov
  rw [Finset.card_union_of_disjoint hdis,Finset.card_univ] at total
  have edges := ht.card_edgeFinset
  have small (S : Finset V) (x : V) (hx : x ∈ S) (lt : G.degree x < 2) :
      (∑ j ∈ S, G.degree j) < S.card * 2 := by
    simpa using Finset.sum_lt_sum (fun j (_ : j ∈ S) => hd j) ⟨x,hx,lt⟩
  have h₁ := small A a (by simp [A]) (by omega)
  by_contra he
  have h₂ := small B i (by simp [B,hi]) (lt_of_le_of_ne (hd i) he)
  obtain ⟨k,hk⟩ := ho
  omega

/-- A word in the simple reflections from S changes the coordinates of an
S-integral weight by integers. -/
theorem parabolicResidues (Q : CoxFactor) (S : Finset Q.B)
    (hC : ∀ i ∈ S, ∀ k ∈ S, ∃ a : ℤ, 2 * bf Q (simpleRoot i) (simpleRoot k) = (a : ℝ))
    (x : Q.B →₀ ℝ) (hx : ∀ i ∈ S, ∃ a : ℤ, 2 * bf Q (simpleRoot i) x = (a : ℝ))
    (w : Q.G) (hw : w ∈ parabolic Q.cs (↑S : Set Q.B)) :
    ∀ i, ∃ a : ℤ, (grp Q w x) i = x i + (a : ℝ) := by
  rw [F16.Glue.parabolic_eq_F9] at hw
  obtain ⟨l,hl,rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hw
  clear hw
  suffices H : (∀ i ∈ S, ∃ a : ℤ, 2 * bf Q (simpleRoot i) (grp Q (Q.cs.wordProd l) x) = (a : ℝ)) ∧
      ∀ i, ∃ a : ℤ, (grp Q (Q.cs.wordProd l) x) i = x i + (a : ℝ) from H.2
  induction l with
  | nil =>
    simpa [grp] using And.intro hx (show ∀ i, ∃ a : ℤ, x i = x i + (a : ℝ) from fun i => ⟨0,by simp⟩)
  | cons k l ih =>
    have hk : k ∈ S := hl _ List.mem_cons_self
    obtain ⟨hrow,hcoord⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem k hj))
    let y := grp Q (Q.cs.wordProd l) x
    obtain ⟨a,ha⟩ := hrow k hk
    have step : grp Q (Q.cs.simple k) y = y - (a : ℝ) • simpleRoot k := by
      rw [grp,F16.Glue.geometricRepresentation_simple_apply]
      exact congrArg (fun t : ℝ => y - t • simpleRoot k) ha
    simp only [CoxeterSystem.wordProd_cons, U03Aux.grp_mul]
    change (∀ i ∈ S, ∃ c : ℤ, 2 * bf Q (simpleRoot i) (grp Q (Q.cs.simple k) y) = (c : ℝ)) ∧
      ∀ i, ∃ c : ℤ, (grp Q (Q.cs.simple k) y) i = x i + (c : ℝ)
    rw [step]
    constructor
    · intro i hi
      obtain ⟨d,hd⟩ := hrow i hi
      obtain ⟨e,he⟩ := hC i hi k hk
      refine ⟨d - a*e, ?_⟩
      change 2 * bf Q (simpleRoot i) y = (d : ℝ) at hd
      simp only [bf,map_sub,map_smul,smul_eq_mul,Int.cast_sub,Int.cast_mul] at hd he ⊢
      linarith [congrArg (fun t : ℝ => (a:ℝ)*t) he]
    · intro i
      obtain ⟨d,hd⟩ := hcoord i
      change y i = x i + (d : ℝ) at hd
      by_cases hi : i = k
      · subst i
        refine ⟨d-a,?_⟩
        simp [Finsupp.sub_apply,Finsupp.smul_apply,simpleRoot,hd]
        ring
      · exact ⟨d,by simp [Finsupp.sub_apply,Finsupp.smul_apply,simpleRoot,hi,Ne.symm hi,hd]⟩

private noncomputable def markVector (Q : CoxFactor) (S : Finset Q.B) (T : Finset S) : Q.B →₀ ℝ :=
  ∑ j ∈ T, (1/2 : ℝ) • simpleRoot j.val

private theorem markCoord (Q : CoxFactor) (S : Finset Q.B) (T : Finset S) (i : S) :
    markVector Q S T i.val = if i ∈ T then (1/2 : ℝ) else 0 := by
  classical
  simp [markVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply,
    ← Subtype.ext_iff, mul_ite]

open Classical in
theorem oppositionPreservesMarks (Q : CoxFactor) (S : Finset Q.B) (T : Finset S)
    (hs : ∀ i j, (Gr Q).Adj i j → bf Q (simpleRoot i) (simpleRoot j) = -1/2)
    (even : ∀ i : S, Even ((T.filter fun j => (Gr Q).Adj i.val j.val).card))
    (p : Equiv.Perm S) (hop : ∀ i : S, grp Q (longest Q.cs (S : Set Q.B)) (simpleRoot i.val) =
      -simpleRoot (p i).val) : ∀ i : S, p i ∈ T ↔ i ∈ T := by
  classical
  let x := markVector Q S T
  let w := longest Q.cs (S : Set Q.B)
  have gram (i j : Q.B) :
      bf Q (simpleRoot i) (simpleRoot j) =
      (if j = i then 1 else 0) + (if (Gr Q).Adj i j then -1/2 else 0) := by
    by_cases he : j = i
    · subst j; simp [bf, F16.Glue.geometricForm_simpleRoot_self]
    · by_cases ha : (Gr Q).Adj i j
      · simp [he,ha,hs _ _ ha]
      · have hz : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
          by_contra fun h => ha ((adj_iff Q i j).2 ⟨he,h⟩)
        simp [he,ha,hz]
  have intGram (i : Q.B) (_ : i ∈ S) (j : Q.B) (_ : j ∈ S) :
      ∃ a : ℤ, 2 * bf Q (simpleRoot i) (simpleRoot j) = (a : ℝ) := by
    rw [gram]
    split_ifs
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  have row (i : Q.B) (hi : i ∈ S) : ∃ a : ℤ, 2 * bf Q (simpleRoot i) x = (a : ℝ) := by
    let k : S := ⟨i,hi⟩
    obtain ⟨d,hd⟩ := even k
    have hsum : 2 * bf Q (simpleRoot i) x = ∑ j ∈ T, bf Q (simpleRoot i) (simpleRoot j.val) := by
      simp only [x,markVector,bf,map_sum,map_smul,smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    simp_rw [gram]
    rw [Finset.sum_add_distrib]
    have e₁ : (∑ j ∈ T, (if j.val = i then (1 : ℝ) else 0)) = if k ∈ T then 1 else 0 := by
      change (∑ j ∈ T, (if j.val = k.val then (1 : ℝ) else 0)) = _
      simp [← Subtype.ext_iff]
    have e₂ : (∑ j ∈ T, (if (Gr Q).Adj i j.val then (-1/2 : ℝ) else 0)) = -(d : ℝ) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (((T.filter fun j => (Gr Q).Adj k.val j.val).card : ℕ) : ℝ) * _ = _
      rw [hd, Nat.cast_add]; ring
    rw [e₁,e₂]
    by_cases h : k ∈ T
    · exact ⟨1-(d:ℤ),by simp [h]; ring⟩
    · exact ⟨-(d:ℤ),by simp [h]⟩
  have resid := parabolicResidues Q S intGram x row w (U22iAux.Deodhar.longest_spec Q S).1
  have action : grp Q w x = -markVector Q S (T.image p) := by
    simp only [x,markVector,map_sum,map_smul,w,hop,smul_neg,Finset.sum_neg_distrib,
      Finset.sum_image (fun _ _ _ _ h => p.injective h)]
  intro i
  obtain ⟨a,ha⟩ := resid (p i).val
  rw [action,Finsupp.neg_apply,markCoord] at ha
  change -(if p i ∈ T.image p then (1/2 : ℝ) else 0) =
    markVector Q S T (p i).val + (a : ℝ) at ha
  rw [markCoord] at ha
  simp only [Finset.mem_image, p.injective.eq_iff, exists_eq_right] at ha
  by_contra hn
  have he : (2:ℝ) * (a:ℝ) = -1 := by
    by_cases hi : i ∈ T <;> by_cases hj : p i ∈ T <;> simp_all <;> linarith
  have he' : (2:ℤ)*a = -1 := by exact_mod_cast he
  omega

abbrev cut {V : Type} (G : SimpleGraph V) (b : V) := G.induce {i | i ≠ b}

theorem uniqueAttachment {V : Type} {G : SimpleGraph V} (ht : G.IsAcyclic) (b : V)
    (D : (cut G b).ConnectedComponent) (u v : D) (hu : G.Adj b u.val.val)
    (hv : G.Adj b v.val.val) : u = v := by
  let e : D.toSimpleGraph →g G := ⟨fun j => j.val.val, fun h => h⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  obtain ⟨p,hp⟩ := D.connected_toSimpleGraph.exists_isPath u v
  let q := p.map e
  have fresh : b ∉ q.support := by
    rw [show q.support = _ from p.support_map e]
    rintro h
    obtain ⟨j,_,hj⟩ := List.mem_map.mp h
    exact j.val.property hj
  have hp' : q.IsPath := hp.map inj
  have path : (SimpleGraph.Walk.cons hu q).IsPath := hp'.cons fresh
  have he := ht.eq_snd_of_adj_start path hv (SimpleGraph.Walk.end_mem_support _)
  apply Subtype.ext
  apply Subtype.ext
  simpa only [SimpleGraph.Walk.snd_cons] using he.symm

open Classical in
private theorem degreeOnSubset {V : Type} [Fintype V] (G : SimpleGraph V) (s : Set V) (v : s) :
    ((G.induce s).neighborSet v).ncard ≤ (G.neighborSet v.val).ncard := by
  rw [← Set.ncard_image_of_injective _ (@Subtype.val_injective _ (· ∈ s))]
  exact Set.ncard_le_ncard (by rintro _ ⟨j,hj,rfl⟩; exact hj)

open Classical in
theorem armMark {V : Type} [Fintype V] (G : SimpleGraph V) (b : V)
    (ht : G.IsAcyclic) (col : V → Bool) (hc : ∀ i j, G.Adj i j → col i ≠ col j)
    (hd : ∀ i, i ≠ b → (G.neighborSet i).ncard ≤ 2)
    (D : (cut G b).ConnectedComponent) (ho : Odd (Nat.card D))
    (u : D) (hu : G.Adj b u.val.val) :
    ∃ M : Finset V, (∀ j ∈ M, ∃ k : D, k.val.val = j) ∧
      (∀ j, G.Adj b j → (j ∈ M ↔ j = u.val.val)) ∧
      ∀ i, i ≠ b → Even ((M.filter fun j => G.Adj i j).card) := by
  classical
  let A := D.toSimpleGraph
  let e (v : D) : V := v.val.val
  have einj : Function.Injective e := fun _ _ he => Subtype.ext (Subtype.ext he)
  let T := Finset.univ.filter (fun j : D => col (e j) = col (e u))
  let M := T.image e
  have hm {j : V} : j ∈ M ↔ ∃ k : D, col (e k) = col (e u) ∧ e k = j := by simp [M,T]
  have tree : A.IsTree := (ht.induce {i | i ≠ b}).isTree_connectedComponent D
  have neigh (i : D) : (A.neighborFinset i).image e = (G.neighborFinset (e i)).erase b := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨k.val.property, (G.mem_neighborFinset _ _).2 ((A.mem_neighborFinset _ _).1 hk)⟩
    · intro hj
      obtain ⟨hne,haj⟩ := Finset.mem_erase.mp hj
      let k : {k : V // k ≠ b} := ⟨j,hne⟩
      have edge : (cut G b).Adj i.val k := (G.mem_neighborFinset _ _).1 haj
      have hk : k ∈ D.supp := D.mem_supp_of_adj_mem_supp i.property edge
      exact Finset.mem_image.mpr ⟨⟨k,hk⟩,(A.mem_neighborFinset _ _).2 edge,rfl⟩
  have deg (i : D) : A.degree i ≤ 2 := by
    have h := Finset.card_le_card (Finset.erase_subset b (G.neighborFinset (e i)))
    rw [← neigh,Finset.card_image_of_injective _ einj] at h
    apply h.trans
    simpa only [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.ncard_neighborSet]
      using (hd (e i) i.val.property)
  have rootDeg : A.degree u ≤ 1 := by
    have h := congrArg Finset.card (neigh u)
    rw [Finset.card_image_of_injective _ einj, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).2 hu.symm),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h
    have hr := hd (e u) u.val.property
    rw [SimpleGraph.ncard_neighborSet] at hr
    exact h.trans_le (Nat.sub_le_sub_right hr 1)
  refine ⟨M, fun j hj => (hm.mp hj).imp fun k h => h.2, ?_, ?_⟩
  · intro j hj
    constructor
    · intro hh
      obtain ⟨k,_,rfl⟩ := hm.mp hh
      exact congrArg e (uniqueAttachment ht b D k u hj hu)
    · rintro rfl
      exact hm.mpr ⟨u,rfl,rfl⟩
  · intro j hj
    by_cases inside : ∃ i : D, e i = j
    · obtain ⟨i,rfl⟩ := inside
      by_cases hcol : col (e i) = col (e u)
      · have he : (M.filter fun k => G.Adj (e i) k) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro k hk
          obtain ⟨hkm,hadj⟩ := Finset.mem_filter.mp hk
          obtain ⟨l,hl,rfl⟩ := hm.mp hkm
          exact hc _ _ hadj (hcol.trans hl.symm)
        simp [he]
      · have he : (M.filter fun k => G.Adj (e i) k) = (A.neighborFinset i).image e := by
          ext k
          constructor
          · intro hk
            obtain ⟨hm',hedge⟩ := Finset.mem_filter.mp hk
            obtain ⟨l,_,rfl⟩ := hm.mp hm'
            exact Finset.mem_image.mpr ⟨l,(A.mem_neighborFinset _ _).2 hedge,rfl⟩
          · intro hk
            obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
            have he : G.Adj (e i) (e l) := (A.mem_neighborFinset _ _).1 hl
            have hdif := hc _ _ he
            have hsame : col (e l) = col (e u) := by
              cases h₁ : col (e i) <;> cases h₂ : col (e l) <;> cases h₃ : col (e u) <;> simp_all
            exact Finset.mem_filter.mpr ⟨hm.mpr ⟨l,hsame,rfl⟩,he⟩
        have dn := oddArmDegree A tree (fun k => col (e k)) (fun k l h => hc _ _ h) deg
          (by simpa only [Nat.card_eq_fintype_card] using ho) u rootDeg i hcol
        rw [he,Finset.card_image_of_injective _ einj,SimpleGraph.card_neighborFinset_eq_degree,dn]
        decide
    · have he : (M.filter fun k => G.Adj j k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hkm,hjk⟩ := Finset.mem_filter.mp hk
        obtain ⟨l,_,rfl⟩ := hm.mp hkm
        let v : {k : V // k ≠ b} := ⟨j,hj⟩
        have edge : (cut G b).Adj l.val v := hjk.symm
        exact inside ⟨⟨v,D.mem_supp_of_adj_mem_supp l.property edge⟩,rfl⟩
      simp [he]

private theorem atMostTwo {V : Type} {G : SimpleGraph V} {i a b c : V}
    (hd : (G.neighborSet i).ncard ≤ 2) (hf : (G.neighborSet i).Finite)
    (ha : G.Adj i a) (hb : G.Adj i b) (hc : G.Adj i c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  classical
  by_contra! hn
  have hs : ({a,b,c} : Set V) ⊆ G.neighborSet i := by
    intro k hk
    rcases (show k = a ∨ k = b ∨ k = c by simpa using hk) with rfl|rfl|rfl <;> assumption
  have h := Set.ncard_le_ncard hs hf
  simp [hab,hn.1.symm,hn.2.symm] at h
  omega

open Classical in
theorem oddTreeRigidity {V : Type} [Fintype V] (G : SimpleGraph V) (b : V)
    (ht : G.IsTree) (col : V → Bool) (hc : ∀ i j, G.Adj i j → col i ≠ col j)
    (hd : ∀ i, i ≠ b → (G.neighborSet i).ncard ≤ 2) (hb : (G.neighborSet b).ncard = 3)
    (ho : ∀ D : (cut G b).ConnectedComponent, Odd (Nat.card D))
    (p : Equiv.Perm V) (hp : ∀ i j, G.Adj i j ↔ G.Adj (p i) (p j))
    (hm : ∀ M : Finset V, (∀ i : V, Even ((M.filter fun j => G.Adj i j).card)) →
      ∀ i, p i ∈ M ↔ i ∈ M) : ∀ i, p i = i := by
  classical
  have hns : p '' (G.neighborSet b) = G.neighborSet (p b) := by
    ext z
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact (hp b k).mp hk
    · obtain ⟨j,rfl⟩ := p.surjective z
      intro h
      exact ⟨j,(hp b j).mpr h,rfl⟩
  have fixed : p b = b := by
    by_contra hh
    have h := hd (p b) hh
    rw [← hns,Set.ncard_image_of_injective _ p.injective,hb] at h
    omega
  have arm (u : V) (hu : G.Adj b u) : p u = u := by
    by_contra neq
    have hu' : G.Adj b (p u) := by simpa only [fixed] using (hp _ _).mp hu
    obtain ⟨z,hz,hzu,hzp⟩ : ∃ z, G.Adj b z ∧ z ≠ u ∧ z ≠ p u := by
      by_contra! hn
      have sub : G.neighborSet b ⊆ ({u,p u} : Set V) := by
        intro z h
        by_cases he : z = u
        · simp [he]
        · simp [hn z h he]
      have h := Set.ncard_le_ncard sub
      rw [hb,Set.ncard_pair (Ne.symm neq)] at h
      omega
    let H := cut G b
    let uu : {v : V // v ≠ b} := ⟨u,hu.ne'⟩
    let zz : {v : V // v ≠ b} := ⟨z,hz.ne'⟩
    let D := H.connectedComponentMk uu
    let E := H.connectedComponentMk zz
    let du : D := ⟨uu,rfl⟩
    let ez : E := ⟨zz,rfl⟩
    obtain ⟨M,hM,mB,mE⟩ := armMark G b ht.isAcyclic col hc hd D (ho D) du hu
    obtain ⟨N,hN,nB,nE⟩ := armMark G b ht.isAcyclic col hc hd E (ho E) ez hz
    have dis : Disjoint M N := by
      apply Finset.disjoint_left.mpr
      intro j hm' hn'
      obtain ⟨k,hk⟩ := hM j hm'
      obtain ⟨l,hl⟩ := hN j hn'
      have he : k.val = l.val := Subtype.ext (hk.trans hl.symm)
      have hDE : D = E := SimpleGraph.ConnectedComponent.eq_of_common_vertex k.property (he ▸ l.property)
      have hmem : zz ∈ D.supp := hDE ▸ ez.property
      exact hzu (congrArg (fun d : D => d.val.val) (uniqueAttachment ht.isAcyclic b D ⟨zz,hmem⟩ du hz hu))
    have good (i : V) : Even (((M ∪ N).filter fun j => G.Adj i j).card) := by
      rw [Finset.filter_union,Finset.card_union_of_disjoint
        (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      by_cases hi : i = b
      · subst i
        have one (T : Finset V) (a : V) (ha : G.Adj b a)
            (hT : ∀ j, G.Adj b j → (j ∈ T ↔ j = a)) : (T.filter fun j => G.Adj b j) = {a} := by
          ext j
          simp only [Finset.mem_filter,Finset.mem_singleton]
          exact ⟨fun h => (hT _ h.2).mp h.1,fun e => e ▸ ⟨(hT a ha).mpr rfl,ha⟩⟩
        rw [one M u hu mB,one N z hz nB]
        simp
      · exact (mE i hi).add (nE i hi)
    have hpu := (hm (M ∪ N) good u).mpr (Finset.mem_union_left _ ((mB _ hu).mpr rfl))
    rcases Finset.mem_union.mp hpu with η | η
    · exact neq ((mB _ hu').mp η)
    · exact hzp ((nB _ hu').mp η).symm
  have spread (i j : V) (e : G.Adj i j) (hi : p i = i)
      (all : ∀ k, G.Adj i k → p k = k) : ∀ k, G.Adj j k → p k = k := by
    have hj := all _ e
    by_cases h : j = b
    · exact h ▸ arm
    intro k hk
    by_cases hki : k = i
    · simpa [hki] using hi
    have hadj : G.Adj j (p k) := by simpa only [hj] using (hp _ _).mp hk
    exact (atMostTwo (hd j h) (Set.toFinite _) e.symm hk hadj (Ne.symm hki)).resolve_left
      (fun he => hki (p.injective (he.trans hi.symm)))
  have walk {a z : V} (w : G.Walk a z) (ha : p a = a) (hall : ∀ j, G.Adj a j → p j = j) : p z = z := by
    induction w with
    | nil => exact ha
    | cons e w ih => exact ih (hall _ e) (spread _ _ e ha hall)
  exact fun i => walk (ht.connected.preconnected b i).some fixed arm

private theorem walkClosed {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (step : ∀ i j, G.Adj i j → P i → P j) {a b : V} (w : G.Walk a b) (ha : P a) : P b := by
  induction w with
  | nil => exact ha
  | cons e _ ih => exact ih (step _ _ e ha)

theorem componentImage (Q : CoxFactor) {V : Type} (G : SimpleGraph V) (e : V → Q.B →₀ ℝ)
    (hadj : ∀ i j, G.Adj i j ↔ Jn Q (e i) (e j)) (D : G.ConnectedComponent) :
    IsCompS Q (Set.range e) (e '' D.supp) := by
  refine ⟨Set.image_subset_range .., D.nonempty_supp.image e, ?_, ?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,rfl⟩ hij
    exact ⟨j,D.mem_supp_of_adj_mem_supp hi ((hadj _ _).2 hij),rfl⟩
  · intro T hT nonempty closed
    refine Set.Subset.antisymm hT ?_
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨i,hi,rfl⟩ := hT hx
    rintro _ ⟨j,hj,rfl⟩
    let i' : D := ⟨i,hi⟩
    let j' : D := ⟨j,hj⟩
    exact walkClosed (fun k : D => e k.val ∈ T) (fun k l h hk =>
      closed _ hk _ ⟨l.val,l.property,rfl⟩ ((hadj _ _).1 h))
      (D.connected_toSimpleGraph.preconnected i' j').some hx

theorem chartConnected (Q : CoxFactor) {V : Type} (G : SimpleGraph V) (e : V → Q.B →₀ ℝ)
    (ei : Function.Injective e) (hadj : ∀ i j, G.Adj i j ↔ Jn Q (e i) (e j))
    (Z : Set (Q.B →₀ ℝ)) (h : IsCompS Q Z (Set.range e)) (t : V) : G.Connected := by
  refine { preconnected := ?_, nonempty := ⟨t⟩ }
  intro i j
  let D := G.connectedComponentMk i
  have ci := componentImage Q G e hadj D
  have eq := h.2.2.2 _ ci.1 ci.2.1 ci.2.2.1
  obtain ⟨k,hk,he⟩ := (show e j ∈ e '' D.supp by rw [eq]; exact ⟨j,rfl⟩)
  exact D.reachable_of_mem_supp rfl (ei he ▸ hk)

theorem chartOdd (Q : CoxFactor) {V : Type} (G : SimpleGraph V) (e : V → Q.B →₀ ℝ)
    (ei : Function.Injective e) (hadj : ∀ i j, G.Adj i j ↔ Jn Q (e i) (e j))
    (t : V) (Z : Set (Q.B →₀ ℝ)) (h : OddShape Q Z (Set.range e) (e t)) :
    ∀ D : (cut G t).ConnectedComponent, Odd (Nat.card D) := by
  intro D
  let f (k : {v : V // v ≠ t}) := e k.val
  have hf : Function.Injective f := ei.comp Subtype.val_injective
  have eq : Set.range e \ {e t} = Set.range f := by
    ext x
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨⟨i,fun he => hi (by simp [he])⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i.val,rfl⟩,fun he => i.property (ei (Set.mem_singleton_iff.mp he))⟩
  have ci := componentImage Q (cut G t) f (fun i j => hadj i.val j.val) D
  rw [← eq] at ci
  have odd := h.2.2.2 _ ci
  rwa [Set.ncard_image_of_injective _ hf, D.ncard_supp] at odd

theorem standardOddOpposition (dk : DKIT.DKIT_T) (Q : CoxFactor) (g : Q.G) (S : Finset Q.B)
    (t : S) (Z : Set (Q.B →₀ ℝ))
    (ho : OddShape Q Z (Set.range fun i : S => grp Q g (simpleRoot i.val)) (grp Q g (simpleRoot t.val))) :
    ∀ i : S, grp Q (longest Q.cs (S : Set Q.B)) (simpleRoot i.val) = -simpleRoot i.val := by
  classical
  let G := (Gr Q).induce (S : Set Q.B)
  let e (i : S) := grp Q g (simpleRoot i.val)
  have ei : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (F44.Vert.simpleRoot_injective (F16.Glue.geometricRepresentation_apply_injective Q.cs g hij))
  have adj (i j : S) : G.Adj i j ↔ Jn Q (e i) (e j) := by
    change (Gr Q).Adj i.val j.val ↔ _
    rw [adj_iff]
    have pair : bf Q (e i) (e j) = bf Q (simpleRoot i.val) (simpleRoot j.val) :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs g _ _
    simp only [Jn,pair,ne_eq,ei.eq_iff,Subtype.val_inj]
    tauto
  have hset : e '' (G.neighborSet t) = {v | v ∈ Set.range e ∧ Jn Q (e t) v} := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,(adj t i).1 hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,(adj t i).2 hi,rfl⟩
  have hb : (G.neighborSet t).ncard = 3 := by
    rw [← Set.ncard_image_of_injective _ ei,hset]
    exact ho.2.2.1
  obtain ⟨ht,hd,hu,hs⟩ := dk Q
  have upper (i : Q.B) : ((Gr Q).neighborSet i).ncard ≤ 3 := by rw [neighbors]; exact hd i
  have big (i : S) := degreeOnSubset (Gr Q) (S : Set Q.B) i
  have br : Br Q t.val := by
    change {j | j ≠ t.val ∧ bf Q (simpleRoot t.val) (simpleRoot j) ≠ 0}.ncard = _
    rw [← neighbors]
    exact le_antisymm (upper _) (by simpa only [← hb] using big t)
  have low (i : S) (hi : i ≠ t) : (G.neighborSet i).ncard ≤ 2 := by
    by_contra! h
    have hbr : Br Q i.val := by
      have eq : ((Gr Q).neighborSet i.val).ncard = 3 := le_antisymm (upper _) (le_trans (by omega : 3 ≤ (G.neighborSet i).ncard) (big i))
      rwa [neighbors] at eq
    exact hi (Subtype.ext (hu _ _ hbr br))
  have simple (i j : Q.B) (ha : (Gr Q).Adj i j) := hs t.val br i j
    ((adj_iff Q i j).1 ha).1.symm ((adj_iff Q i j).1 ha).2
  let w := longest Q.cs (S : Set Q.B)
  obtain ⟨p,hop⟩ := U22iAux.Deodhar.longest_opposition Q S
  have hp (i j : S) : G.Adj i j ↔ G.Adj (p i) (p j) := by
    change (Gr Q).Adj i.val j.val ↔ (Gr Q).Adj (p i).val (p j).val
    have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs w (simpleRoot i.val) (simpleRoot j.val)
    change bf Q (grp Q w (simpleRoot i.val)) (grp Q w (simpleRoot j.val)) = _ at hh
    rw [show grp Q w (simpleRoot i.val) = _ from hop i,show grp Q w (simpleRoot j.val) = _ from hop j] at hh
    simp only [bf,map_neg,LinearMap.neg_apply,neg_neg] at hh
    rw [adj_iff,adj_iff]
    simp only [bf,hh,ne_eq,Subtype.val_inj,p.injective.eq_iff]
  have col (i j : S) (ha : G.Adj i j) : Q.chi.colour i.val ≠ Q.chi.colour j.val := by
    obtain ⟨hne,hn⟩ := (adj_iff Q i.val j.val).mp ha
    apply F16.Glue.colour_ne_of_adj Q.chi
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨hne.symm,Or.inl fun hh => hn ?_⟩
    rw [bf,F16.Glue.geometricForm_simpleRoot_simpleRoot,hh]
    norm_num [Real.cos_pi_div_two]
  have tree : G.IsTree := ⟨chartConnected Q G e ei adj Z ho.1 t,ht.isAcyclic.induce _⟩
  have fixed := oddTreeRigidity G t tree (fun i => Q.chi.colour i.val) col low hb
    (chartOdd Q G e ei adj t Z ho) p hp (fun M hm => oppositionPreservesMarks Q S M simple hm p hop)
  intro i
  simpa only [fixed] using hop i

end HXDGRMAux

theorem DGRM.unitProof_DGRM : DGRM.UNIT_DGRM := by
  intro hsys hkit
  refine ⟨HXDGRMAux.diagram hkit, ?_⟩
  intro Q X y C b ho
  obtain ⟨g,S,t,rfl,ht⟩ := HXDGRMAux.oddComponentChart hsys.1 Q X y C b ho
  apply HXDGRMAux.conjugateLongest Q g S
  exact HXDGRMAux.standardOddOpposition hkit Q g S t _ (ht ▸ ho)

namespace HXPARAux

set_option linter.unusedSectionVars false

open Matrix

section Congruence

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tr_sq_add (X Y : Matrix V V ℤ) :
    trace ((X + Y) * (X + Y)) = trace (X * X) + trace (Y * Y) + 2 * trace (X * Y) := by
  rw [add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm Y X]
  ring

/-- `tr(Z^2) = tr(Z) mod 2` for every integer matrix. -/
theorem tr_two (Z : Matrix V V ℤ) : (2 : ℤ) ∣ trace (Z * Z) - trace Z := by
  induction Z using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    rw [tr_sq_add, trace_add]
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    exact ⟨x + y + trace (X * Y), by linarith⟩
  | h_std_basis i j c =>
    by_cases h : i = j
    · subst h
      rw [single_mul_single_same, trace_single_eq_same, trace_single_eq_same]
      have := Int.even_mul_pred_self c
      rw [mul_sub, mul_one] at this
      exact this.two_dvd
    · rw [single_mul_single_of_ne _ _ _ _ (Ne.symm h), trace_single_eq_of_ne _ _ _ h]
      simp

/-- `tr(Z^4) = tr(Z^2) mod 4` for every integer matrix: the difference is additive modulo 4. -/
theorem tr_four (Z : Matrix V V ℤ) : (4 : ℤ) ∣ trace ((Z * Z) * (Z * Z)) - trace (Z * Z) := by
  induction Z using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    have e : (X + Y) * (X + Y) = (X * X + Y * Y) + (X * Y + Y * X) := by noncomm_ring
    have c1 : trace ((X * X) * (X * Y)) = trace ((X * X) * (Y * X)) := by
      rw [show (X * X) * (X * Y) = X * (X * X * Y) by noncomm_ring, trace_mul_comm]
      congr 1; noncomm_ring
    have c2 : trace ((Y * Y) * (X * Y)) = trace ((Y * Y) * (Y * X)) := by
      rw [show (Y * Y) * (X * Y) = (Y * Y * X) * Y by noncomm_ring, trace_mul_comm]
      congr 1; noncomm_ring
    have c3 : trace ((Y * X) * (Y * X)) = trace ((X * Y) * (X * Y)) := by
      rw [show (Y * X) * (Y * X) = Y * (X * Y * X) by noncomm_ring, trace_mul_comm]
      congr 1; noncomm_ring
    have c4 : trace ((X * Y) * (Y * X)) = trace ((X * X) * (Y * Y)) := by
      rw [show (X * Y) * (Y * X) = (X * Y * Y) * X by noncomm_ring, trace_mul_comm]
      congr 1; noncomm_ring
    have h4 : trace (((X + Y) * (X + Y)) * ((X + Y) * (X + Y))) =
        trace ((X * X) * (X * X)) + trace ((Y * Y) * (Y * Y)) + 2 * trace ((X * Y) * (X * Y)) +
        4 * (trace ((X * X) * (Y * Y)) + trace ((X * X) * (Y * X)) + trace ((Y * Y) * (Y * X))) := by
      rw [e, tr_sq_add, tr_sq_add, tr_sq_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, c1, c2, c3, c4]
      ring
    have h2 := tr_sq_add X Y
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    obtain ⟨z, hz⟩ := tr_two (X * Y)
    refine ⟨x + y + z + (trace ((X * X) * (Y * Y)) + trace ((X * X) * (Y * X)) + trace ((Y * Y) * (Y * X))), ?_⟩
    rw [h4, h2]
    linarith
  | h_std_basis i j c =>
    by_cases h : i = j
    · subst h
      rw [single_mul_single_same, single_mul_single_same, trace_single_eq_same, trace_single_eq_same]
      obtain ⟨k, hk | hk⟩ := Int.even_or_odd' c
      · exact ⟨4 * k ^ 4 - k ^ 2, by rw [hk]; ring⟩
      · exact ⟨4 * k ^ 4 + 8 * k ^ 3 + 5 * k ^ 2 + k, by rw [hk]; ring⟩
    · rw [single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
      simp

end Congruence

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The adjacency matrix. -/
def adjM (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ := Matrix.of fun i j => if G.Adj i j then 1 else 0

theorem adjM_apply (i j : V) : adjM G i j = if G.Adj i j then 1 else 0 := rfl

/-- In a graph without circuits two different nodes have at most one common neighbour. -/
theorem common_unique (hG : G.IsAcyclic) {i j k l : V} (hij : i ≠ j) (hk : G.Adj i k) (hk' : G.Adj k j)
    (hl : G.Adj i l) (hl' : G.Adj l j) : k = l := by
  let p : G.Path i j := ⟨.cons hk (.cons hk' .nil), by simp [hij, hk.ne, hk'.ne]⟩
  let q : G.Path i j := ⟨.cons hl (.cons hl' .nil), by simp [hij, hl.ne, hl'.ne]⟩
  have h := congrArg (fun r : G.Path i j => (r : G.Walk i j).support) ((hG.subsingleton_path i j).elim p q)
  simpa [p, q] using h

theorem sq_apply (i j : V) : (adjM G * adjM G) i j =
    ∑ k, (if G.Adj i k ∧ G.Adj k j then (1 : ℤ) else 0) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : G.Adj i k <;> by_cases h' : G.Adj k j <;> simp [adjM_apply, h, h']

theorem sq_diag (i : V) : (adjM G * adjM G) i i = G.degree i := by
  rw [sq_apply]
  simp only [G.adj_comm _ i, and_self]
  simp [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

theorem sq_off (hG : G.IsAcyclic) {i j : V} (hij : i ≠ j) :
    (adjM G * adjM G) i j * (adjM G * adjM G) j i =
      (adjM G * adjM G) i j := by
  have hs : (adjM G * adjM G) j i = (adjM G * adjM G) i j := by
    rw [sq_apply, sq_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [G.adj_comm, and_comm]
  rw [hs, sq_apply]
  by_cases h : ∃ k, G.Adj i k ∧ G.Adj k j
  · obtain ⟨k, hk, hk'⟩ := h
    have : ∑ l, (if G.Adj i l ∧ G.Adj l j then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single k (fun l _ hl => ite_eq_right (fun h => hl (common_unique hG hij h.1 h.2 hk hk')))
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp [hk, hk']
    rw [this]; rfl
  · push Not at h
    rw [Finset.sum_eq_zero (fun l _ => ite_eq_right (fun hh => h l hh.1 hh.2))]; rfl

theorem row_sum (k : V) : ∑ i, adjM G k i = G.degree k := by
  simp [adjM_apply, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

theorem sq_total : ∑ i, ∑ j, (adjM G * adjM G) i j = ∑ k, (G.degree k : ℤ) ^ 2 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, row_sum]
  rw [Finset.sum_congr rfl (fun i _ => show adjM G i k = adjM G k i by
    simp [adjM_apply, G.adj_comm]), row_sum, sq]

/-- `tr(A^2) = sum of the degrees`. -/
theorem tr_A2 : trace (adjM G * adjM G) = ∑ i, (G.degree i : ℤ) :=
  Finset.sum_congr rfl fun i _ => sq_diag i

/-- `tr(A^4) = 2 sum d^2 - sum d` in a graph without circuits. -/
theorem tr_A4 (hG : G.IsAcyclic) :
    trace ((adjM G * adjM G) * (adjM G * adjM G)) =
      2 * ∑ i, (G.degree i : ℤ) ^ 2 - ∑ i, (G.degree i : ℤ) := by
  set S := adjM G * adjM G with hS
  have key : ∀ i j, S i j * S j i = S i j + if i = j then ((G.degree i : ℤ) ^ 2 - G.degree i) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, hS, sq_diag]; ring
    · rw [ite_eq_right h, add_zero, hS, sq_off hG h]
  have : trace (S * S) = ∑ i, ∑ j, S i j * S j i := by
    simp [trace, Matrix.mul_apply]
  rw [this]
  simp_rw [key, Finset.sum_add_distrib]
  rw [hS, sq_total]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_sub_distrib]
  ring

theorem degree_total (hT : G.IsTree) : ∑ i, (G.degree i : ℤ) = 2 * (Fintype.card V : ℤ) - 2 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  have h3 : ((∑ i, G.degree i : ℕ) : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by rw [h1]; push_cast; rfl
  push_cast at h3
  rw [h3]
  omega

/-- A tree with one node of degree three and no other node of degree above two: the sum of the squares of the degrees. -/
theorem degree_sq_total (hT : G.IsTree) (a : V) (da : G.degree a = 3) (hd : ∀ i, i ≠ a → G.degree i ≤ 2) :
    ∑ i, (G.degree i : ℤ) ^ 2 = 4 * (Fintype.card V : ℤ) - 4 := by
  have pos : ∀ i, 0 < G.degree i := by
    have : Nontrivial V := by
      have h : 0 < G.degree a := by omega
      obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).1 h
      exact ⟨a, b, hb.ne⟩
    exact fun i => hT.connected.preconnected.degree_pos_of_nontrivial i
  have key : ∀ i, (G.degree i : ℤ) ^ 2 = 3 * G.degree i - 2 + if i = a then 2 else 0 := by
    intro i
    by_cases h : i = a
    · subst h; rw [da]; norm_num
    · have h1 := pos i
      have h2 := hd i h
      rw [ite_eq_right h]
      obtain h3 | h3 : G.degree i = 1 ∨ G.degree i = 2 := by omega
      all_goals rw [h3]; norm_num
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, degree_total hT]
  simp
  ring

/-- The trace of the square of the Coxeter element `P * R`, for two involutions with `P + R` the adjacency matrix. -/
theorem tr_cc (hT : G.IsTree) (a : V) (da : G.degree a = 3) (hd : ∀ i, i ≠ a → G.degree i ≤ 2)
    (P R : Matrix V V ℤ) (hs : P + R = adjM G) (hP : P * P = 1) (hR : R * R = 1) :
    trace ((P * R) * (P * R)) = 1 := by
  have e : adjM G * adjM G = (1 + 1) + (P * R + R * P) := by
    rw [← hs, add_mul, mul_add, mul_add, hP, hR]; abel
  have h4 := tr_A4 hT.isAcyclic
  have h2 := tr_A2 (G := G)
  rw [degree_sq_total hT a da hd, degree_total hT] at h4
  rw [degree_total hT] at h2
  have e1 : (P * R) * (R * P) = 1 := by
    rw [show (P * R) * (R * P) = P * (R * R) * P by noncomm_ring, hR, mul_one, hP]
  have e2 : trace ((R * P) * (R * P)) = trace ((P * R) * (P * R)) := by
    rw [show (R * P) * (R * P) = R * (P * R * P) by noncomm_ring, trace_mul_comm]
    congr 1; noncomm_ring
  have one : trace (1 : Matrix V V ℤ) = Fintype.card V := trace_one
  rw [e, tr_sq_add, tr_sq_add (P * R), e1, e2, show ((1 + 1 : Matrix V V ℤ) * (1 + 1)) = (1 + 1) + (1 + 1) by noncomm_ring,
    show ((1 + 1 : Matrix V V ℤ) * (P * R + R * P)) = (P * R + R * P) + (P * R + R * P) by noncomm_ring] at h4
  rw [e] at h2
  simp only [trace_add, one] at h2 h4
  linarith

/-- Nodes on the path between two nodes fixed by an automorphism of a tree are fixed. -/
theorem fixed_path (hT : G.IsTree) (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j))
    {i j : V} (hi : δ i = i) (hj : δ j = j) (p : G.Walk i j) (hp : p.IsPath) : ∀ x ∈ p.support, δ x = x := by
  let f : G →g G := ⟨δ, fun {i j} h => hδ i j h⟩
  let q : G.Walk i j := (p.map f).copy hi hj
  have hq : q.IsPath := by
    simp only [q, SimpleGraph.Walk.isPath_copy]
    exact hp.map δ.injective
  have h := congrArg (fun r : G.Path i j => (r : G.Walk i j).support) ((hT.isAcyclic.subsingleton_path i j).elim ⟨q, hq⟩ ⟨p, hp⟩)
  have h' : p.support.map δ = p.support := by
    simpa [q, f] using h
  intro x hx
  have h2 : p.support.map δ = p.support.map id := by rw [h', List.map_id]
  exact (List.map_inj_left.1 h2) x hx

/-- A fixed node other than the branch node has only fixed neighbours. -/
theorem fixed_nbrs (hT : G.IsTree) (a : V) (hd : ∀ i, i ≠ a → G.degree i ≤ 2)
    (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j)) (inv : ∀ i, δ (δ i) = i) (ha : δ a = a)
    {i : V} (hi : δ i = i) (hia : i ≠ a) {z : V} (hz : G.Adj i z) : δ z = z := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath i a
  have hf := fixed_path hT δ hδ hi ha p hp
  cases p with
  | nil => exact (hia rfl).elim
  | @cons _ k _ h q =>
    have hk : δ k = k := hf k (by simp)
    by_contra hne
    have hz' : G.Adj i (δ z) := by simpa only [hi] using hδ _ _ hz
    have hkz : k ≠ z := fun e => hne (e ▸ hk)
    have hkz' : k ≠ δ z := fun e => hne (by rw [← e, ← hk, e, inv])
    have hs : ({k, z, δ z} : Finset V) ⊆ G.neighborFinset i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simp [hkz, hkz']), Finset.card_insert_of_notMem (by simpa using Ne.symm hne),
      Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at this
    have := hd i hia
    omega

/-- If the automorphism is not the identity, the branch node has exactly two moved neighbours. -/
theorem moved_two (hT : G.IsTree) (a : V) (da : G.degree a = 3) (hd : ∀ i, i ≠ a → G.degree i ≤ 2)
    (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j)) (inv : ∀ i, δ (δ i) = i) (ha : δ a = a)
    (hne : ∃ p, δ p ≠ p) : ((G.neighborFinset a).filter (fun z => δ z ≠ z)).card = 2 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨w⟩ := hT.connected.preconnected a p
  obtain ⟨d, _, h1, h2⟩ := w.exists_boundary_dart {x | δ x = x} ha hp
  have hda : d.fst = a := by
    by_contra h
    exact h2 (fixed_nbrs hT a hd δ hδ inv ha h1 h d.adj)
  set t := d.snd with ht
  have hat : G.Adj a t := by have := d.adj; rw [hda] at this; exact this
  have htm : δ t ≠ t := h2
  have hau : G.Adj a (δ t) := by simpa only [ha] using hδ _ _ hat
  set M := (G.neighborFinset a).filter (fun z => δ z ≠ z) with hM
  have hsub : ({t, δ t} : Finset V) ⊆ M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hM, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ⟨hat, htm⟩
    · exact ⟨hau, fun h => htm (by rw [inv] at h; exact h.symm)⟩
  have hge : 2 ≤ M.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm htm)] at this
  have hle : M.card ≤ 3 := by
    have := Finset.card_filter_le (G.neighborFinset a) (fun z => δ z ≠ z)
    rw [SimpleGraph.card_neighborFinset_eq_degree, da] at this
    exact this
  have hev : M.card % 2 = 0 := by
    have := Finset.sum_involution (s := M) (f := fun _ => (1 : ZMod 2)) (fun x _ => δ x)
      (fun _ _ => by decide) (fun x hx _ => (Finset.mem_filter.1 hx).2)
      (fun x hx => by
        have hx := Finset.mem_filter.1 hx
        rw [hM, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨by simpa only [ha] using hδ _ _ ((G.mem_neighborFinset _ _).1 hx.1), fun h => hx.2 ?_⟩
        exact δ.injective h)
      (fun x _ => inv x)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 this)
  omega

/-- The fixed nodes form a subtree: the number of pairs of joined fixed nodes. -/
theorem fixed_tree (hT : G.IsTree) (a : V)
    (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j)) (ha : δ a = a) :
    ∑ i ∈ Finset.univ.filter (fun i => δ i = i), (((G.neighborFinset i).filter (fun z => δ z = z)).card : ℤ) =
      2 * ((Finset.univ.filter (fun i => δ i = i)).card : ℤ) - 2 := by
  let s : Set V := {i | δ i = i}
  have hconn : (G.induce s).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨a, ha⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a v
    exact ⟨p.induce s (fixed_path hT δ hδ ha hv p hp)⟩
  have ht : (G.induce s).IsTree := ⟨hconn, hT.isAcyclic.induce s⟩
  have h := degree_total ht
  have hc : Fintype.card s = (Finset.univ.filter (fun i => δ i = i)).card := Fintype.card_subtype _
  rw [hc] at h
  rw [← h, ← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun x _ => (x : V)) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hx, x.2⟩
  · intro x hx
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx
    exact ⟨⟨x, hx.2⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hx.1, rfl⟩

/-- The trace of `δ A^2`. -/
theorem tr_dA2 (hT : G.IsTree) (a : V) (da : G.degree a = 3) (hd : ∀ i, i ≠ a → G.degree i ≤ 2)
    (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j)) (inv : ∀ i, δ (δ i) = i) (ha : δ a = a)
    (hne : ∃ p, δ p ≠ p) :
    ∑ i, (adjM G * adjM G) (δ i) i = 2 * ((Finset.univ.filter (fun i => δ i = i)).card : ℤ) + 2 := by
  have h2 := moved_two hT a da hd δ hδ inv ha hne
  have col : ∀ k, ∑ i, (if G.Adj (δ i) k ∧ G.Adj k i then (1 : ℤ) else 0) =
      if δ k = k then (((G.neighborFinset k).filter (fun z => δ z = z)).card : ℤ) + (if k = a then 2 else 0)
        else (if G.Adj a k then 1 else 0) := by
    intro k
    by_cases hk : δ k = k
    · rw [ite_eq_left hk]
      have e : ∀ i, (G.Adj (δ i) k ∧ G.Adj k i) ↔ G.Adj k i := fun i =>
        ⟨fun h => h.2, fun h => ⟨by simpa only [hk] using (hδ _ _ h).symm, h⟩⟩
      simp_rw [e]
      have hdeg : ∑ i, (if G.Adj k i then (1 : ℤ) else 0) = ((G.neighborFinset k).card : ℤ) := by
        rw [SimpleGraph.neighborFinset_eq_filter]; simp
      rw [hdeg, ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset k) (fun z => δ z = z)]
      push_cast
      congr 1
      by_cases hka : k = a
      · subst hka
        rw [ite_eq_left rfl]
        exact_mod_cast h2
      · rw [ite_eq_right hka]
        norm_cast
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz h
        exact h (fixed_nbrs hT a hd δ hδ inv ha hk hka ((G.mem_neighborFinset _ _).1 hz))
    · rw [ite_eq_right hk]
      have e : ∀ i, (G.Adj (δ i) k ∧ G.Adj k i) ↔ (i = a ∧ G.Adj a k) := by
        intro i
        constructor
        · rintro ⟨h, h'⟩
          have h1 : G.Adj i (δ k) := by simpa only [inv] using hδ _ _ h
          have h3 : G.Adj (δ k) (δ i) := hδ _ _ h'
          have hfix : i = δ i := common_unique hT.isAcyclic (Ne.symm hk) h' h1 h.symm h3.symm
          have hia : i = a := by
            by_contra hh
            exact hk (fixed_nbrs hT a hd δ hδ inv ha hfix.symm hh h'.symm)
          exact ⟨hia, hia ▸ h'.symm⟩
        · rintro ⟨rfl, h⟩
          exact ⟨by rw [ha]; exact h, h.symm⟩
      simp_rw [e]
      by_cases h : G.Adj a k <;> simp [h]
  have hlast : ∑ k ∈ Finset.univ.filter (fun k => ¬ δ k = k), (if G.Adj a k then (1 : ℤ) else 0) = 2 := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun k => ¬ δ k = k ∧ G.Adj a k) = (G.neighborFinset a).filter (fun z => δ z ≠ z) := by
      ext x; simp [and_comm]
    rw [this, h2]; rfl
  simp_rw [sq_apply]
  rw [Finset.sum_comm]
  simp_rw [col]
  rw [Finset.sum_ite, hlast, Finset.sum_add_distrib, fixed_tree hT a δ hδ ha]
  rw [Finset.sum_ite_eq' , ite_eq_left (by simpa using ha)]
  ring

/-- The trace of `δ c` for the Coxeter element `c = P * R`. -/
theorem tr_dc (hT : G.IsTree) (a : V) (da : G.degree a = 3) (hd : ∀ i, i ≠ a → G.degree i ≤ 2)
    (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j)) (inv : ∀ i, δ (δ i) = i) (ha : δ a = a)
    (hne : ∃ p, δ p ≠ p) (P R : Matrix V V ℤ) (hs : P + R = adjM G) (hP : P * P = 1) (hR : R * R = 1)
    (dR : ∀ i j, R (δ i) (δ j) = R i j) :
    ∑ i, (P * R) (δ i) i = 1 := by
  have e : adjM G * adjM G = (1 + 1) + (P * R + R * P) := by
    rw [← hs, add_mul, mul_add, mul_add, hP, hR]; abel
  have h := tr_dA2 hT a da hd δ hδ inv ha hne
  rw [e] at h
  have sw : ∑ i, (R * P) (δ i) i = ∑ i, (P * R) (δ i) i := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm, ← Equiv.sum_comp δ]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [dR, mul_comm]
  have one : ∑ i, (1 : Matrix V V ℤ) (δ i) i = ((Finset.univ.filter (fun i => δ i = i)).card : ℤ) := by
    simp [Matrix.one_apply]
  simp only [Matrix.add_apply, Finset.sum_add_distrib, sw, one] at h
  linarith

/-- **The parity obstruction.** For a tree with one node of degree three, the others of degree at most two, and a nontrivial
involution `δ` of the tree, no power `Z` of `c` has `Z^4 = c^2` and `Z^2 = -δ c`. -/
theorem no_half (hT : G.IsTree) (a : V) (da : G.degree a = 3) (hd : ∀ i, i ≠ a → G.degree i ≤ 2)
    (δ : Equiv.Perm V) (hδ : ∀ i j, G.Adj i j → G.Adj (δ i) (δ j)) (inv : ∀ i, δ (δ i) = i) (ha : δ a = a)
    (hne : ∃ p, δ p ≠ p) (P R : Matrix V V ℤ) (hs : P + R = adjM G) (hP : P * P = 1) (hR : R * R = 1)
    (dR : ∀ i j, R (δ i) (δ j) = R i j)
    (Z : Matrix V V ℤ) (h4 : (Z * Z) * (Z * Z) = (P * R) * (P * R)) (h2 : ∀ i j, (Z * Z) i j = -(P * R) (δ i) j) : False := by
  have h := tr_four Z
  have e : trace (Z * Z) = -1 := by
    rw [trace, ← tr_dc hT a da hd δ hδ inv ha hne P R hs hP hR dR, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => h2 i i
  rw [h4, tr_cc hT a da hd P R hs hP hR, e] at h
  norm_num at h

end Tree

end HXPARAux

namespace HXPARAux

open F1 F16 F18 HXRF

open Matrix

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Bridge

variable (Q : CoxFactor)

/-- The integer matrix `N` gives the action of `g` in the basis of the simple roots. -/
def Rep (g : Q.G) (N : Matrix Q.B Q.B ℤ) : Prop :=
  ∀ (x : Q.B →₀ ℝ) (j : Q.B), grp Q g x j = ∑ i, (N j i : ℝ) * x i

theorem Rep.mul {g k : Q.G} {M N : Matrix Q.B Q.B ℤ} (hg : Rep Q g M) (hk : Rep Q k N) : Rep Q (g * k) (M * N) := by
  intro x j
  rw [U03Aux.grp_mul, hg]
  simp_rw [hk x, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem Rep.one : Rep Q 1 1 := by
  intro x j
  rw [U03Aux.grp_one]
  simp [Matrix.one_apply]

theorem Rep.pow {g : Q.G} {M : Matrix Q.B Q.B ℤ} (hg : Rep Q g M) (n : ℕ) : Rep Q (g ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using Rep.one Q
  | succ n ih => rw [pow_succ, pow_succ]; exact Rep.mul Q ih hg

theorem Rep.unique {g : Q.G} {M N : Matrix Q.B Q.B ℤ} (h : Rep Q g M) (h' : Rep Q g N) : M = N := by
  ext j i
  have e := (h (simpleRoot i) j).symm.trans (h' (simpleRoot i) j)
  simpa [simpleRoot, Finsupp.single_apply] using e

theorem root_sum (x : Q.B →₀ ℝ) : x = ∑ i, x i • (simpleRoot i : Q.B →₀ ℝ) := by
  ext j
  simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply]

theorem bf_symm (i j : Q.B) : bf Q (simpleRoot i) (simpleRoot j) = bf Q (simpleRoot j) (simpleRoot i) := by
  unfold bf
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, Q.M.symmetric i j]

theorem rep_longest : Rep Q (longest Q.cs Set.univ)
    (Matrix.of fun i j => if U01Aux.oppPerm Q i = j then (-1 : ℤ) else 0) := by
  have inv : ∀ i, U01Aux.oppPerm Q (U01Aux.oppPerm Q i) = i := (F9.opp_univ_involutive Q.cs).1
  intro x j
  conv_lhs => rw [root_sum Q x, map_sum]
  simp_rw [map_smul, U01Aux.longest_simpleRoot16]
  have e : ∀ i, (U01Aux.oppPerm Q i = j) ↔ (U01Aux.oppPerm Q j = i) := fun i =>
    ⟨fun h => by rw [← h, inv], fun h => by rw [← h, inv]⟩
  simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply, e]

/-- The diagram as a graph, as in the diagram facts. -/
def gr : SimpleGraph Q.B := SimpleGraph.fromRel fun i j : Q.B => bf Q (simpleRoot i) (simpleRoot j) ≠ 0

theorem gr_adj (i j : Q.B) : (gr Q).Adj i j ↔ j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := by
  unfold gr
  rw [SimpleGraph.fromRel_adj, bf_symm Q j i, or_self, ne_comm]

open Classical in
theorem gr_degree (i : Q.B) : (gr Q).degree i = {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard := by
  have : {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0} = (((gr Q).neighborFinset i : Finset Q.B) : Set Q.B) := by
    ext j
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, gr_adj]; rfl
  rw [this, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]

open Classical in
/-- The matrix of the product of the simple reflections of one colour, for simple edges. -/
noncomputable def cm (d : Bool) : Matrix Q.B Q.B ℤ :=
  Matrix.of fun j i => if Q.chi.colour j = d then adjM (gr Q) j i - (1 : Matrix Q.B Q.B ℤ) j i
    else (1 : Matrix Q.B Q.B ℤ) j i

theorem rep_colour (he : ∀ i j, i ≠ j → bf Q (simpleRoot i) (simpleRoot j) ≠ 0 → bf Q (simpleRoot i) (simpleRoot j) = -1 / 2)
    (d : Bool) : Rep Q (Q.chi.prod d) (cm Q d) := by
  classical
  intro x j
  rw [U09b2Aux.colour_act]
  have h1 : ∀ i, 2 * bf Q (simpleRoot i) (simpleRoot j) =
      2 * ((1 : Matrix Q.B Q.B ℤ) j i : ℝ) - (adjM (gr Q) j i : ℝ) := by
    intro i
    rw [adjM_apply, Matrix.one_apply]
    by_cases h : j = i
    · subst h
      simp [bf, F16.Glue.geometricForm_simpleRoot_self]
    · by_cases h' : bf Q (simpleRoot i) (simpleRoot j) = 0
      · have : ¬ (gr Q).Adj j i := fun hh => ((gr_adj Q j i).1 hh).2 (by rw [bf_symm, h'])
        simp [h, h', this]
      · have : (gr Q).Adj j i := (gr_adj Q j i).2 ⟨Ne.symm h, by rw [bf_symm]; exact h'⟩
        rw [he i j (Ne.symm h) h']
        norm_num [h, this]
  have h2 : 2 * bf Q x (simpleRoot j) = ∑ i, (2 * ((1 : Matrix Q.B Q.B ℤ) j i : ℝ) - (adjM (gr Q) j i : ℝ)) * x i := by
    conv_lhs => rw [root_sum Q x]
    simp only [bf, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h1 i]; unfold bf; ring
  have h3 : x j = ∑ i, ((1 : Matrix Q.B Q.B ℤ) j i : ℝ) * x i := by simp [Matrix.one_apply]
  by_cases h : Q.chi.colour j = d
  · rw [ite_eq_left h, h2]
    conv_lhs => rw [h3]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cm, Matrix.of_apply, ite_eq_left h]
    push_cast; ring
  · rw [ite_eq_right h, sub_zero]
    conv_lhs => rw [h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cm, Matrix.of_apply, ite_eq_right h]

open Classical in
theorem cm_sum : cm Q true + cm Q false = adjM (gr Q) := by
  ext j i
  simp only [cm, Matrix.add_apply, Matrix.of_apply]
  cases Q.chi.colour j <;> simp

theorem opp_trivial (hT : (gr Q).IsTree)
    (h3 : ∀ i : Q.B, {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard ≤ 3)
    (h1 : ∀ i j : Q.B, {k | k ≠ i ∧ bf Q (simpleRoot i) (simpleRoot k) ≠ 0}.ncard = 3 →
      {k | k ≠ j ∧ bf Q (simpleRoot j) (simpleRoot k) ≠ 0}.ncard = 3 → i = j)
    (he : ∀ i j, i ≠ j → bf Q (simpleRoot i) (simpleRoot j) ≠ 0 → bf Q (simpleRoot i) (simpleRoot j) = -1 / 2)
    (a : Q.B) (ha : {j | j ≠ a ∧ bf Q (simpleRoot a) (simpleRoot j) ≠ 0}.ncard = 3)
    (hm : Q.chi.order / 2 % 2 = 1) : ∀ i, F16.opp Q.cs Set.univ i = i := by
  classical
  by_contra hne
  push Not at hne
  let δ := U01Aux.oppPerm Q
  have hM : ∀ i j, Q.M (δ i) (δ j) = Q.M i j := (F9.opp_univ_involutive Q.cs).2
  have inv : ∀ i, δ (δ i) = i := (F9.opp_univ_involutive Q.cs).1
  have hb : ∀ i j, bf Q (simpleRoot (δ i)) (simpleRoot (δ j)) = bf Q (simpleRoot i) (simpleRoot j) := by
    intro i j
    unfold bf
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    rw [hM]
  have hadj : ∀ i j, (gr Q).Adj (δ i) (δ j) ↔ (gr Q).Adj i j := by
    intro i j
    rw [gr_adj, gr_adj, hb, δ.injective.ne_iff]
  have da : (gr Q).degree a = 3 := by rw [gr_degree]; exact ha
  have hfa : δ a = a := by
    refine h1 _ _ ?_ ha
    rw [← ha, ← Set.ncard_image_of_injective {j | j ≠ a ∧ bf Q (simpleRoot a) (simpleRoot j) ≠ 0} δ.injective]
    congr 1
    ext j
    constructor
    · rintro ⟨hj, hj'⟩
      refine ⟨δ j, ⟨fun h => hj (by rw [← h, inv]), ?_⟩, inv j⟩
      rw [← hb, inv]; exact hj'
    · rintro ⟨k, ⟨hk, hk'⟩, rfl⟩
      exact ⟨δ.injective.ne hk, by rw [hb]; exact hk'⟩
  have hev : Q.chi.order % 2 = 0 := by
    by_contra h
    have ho : Odd Q.chi.order := Nat.odd_iff.mpr (by omega)
    exact (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 ho a hfa
  have hcol : ∀ i, Q.chi.colour (δ i) = Q.chi.colour i := (U01Aux.isColDiag_oppPerm Q (Nat.even_iff.mpr hev)).1.2
  have hd : ∀ i, i ≠ a → (gr Q).degree i ≤ 2 := by
    intro i hi
    have h := h3 i
    have h' : {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard ≠ 3 := fun h => hi (h1 _ _ h ha)
    rw [gr_degree]; omega
  have rt := rep_colour Q he true
  have rf := rep_colour Q he false
  have sq (d : Bool) : cm Q d * cm Q d = 1 := by
    have r := Rep.mul Q (rep_colour Q he d) (rep_colour Q he d)
    rw [U09b2Aux.colour_invol] at r
    exact Rep.unique Q r (Rep.one Q)
  have dR : ∀ i j, cm Q false (δ i) (δ j) = cm Q false i j := by
    intro i j
    simp only [cm, Matrix.of_apply, adjM_apply, Matrix.one_apply, hadj, δ.injective.eq_iff]
    rw [hcol]
  obtain ⟨k, hk⟩ : ∃ k, Q.chi.order = 2 * (2 * k + 1) := ⟨Q.chi.order / 4, by omega⟩
  let c := Q.chi.prod true * Q.chi.prod false
  let C := cm Q true * cm Q false
  have rc : Rep Q c C := Rep.mul Q rt rf
  have hlong : longest Q.cs Set.univ = c ^ (2 * k + 1) := U04Aux.Extreme.HalfTurn.longest_power Q hk
  have hord : c ^ (2 * (2 * k + 1)) = 1 := by rw [← hk]; exact pow_orderOf_eq_one c
  refine no_half hT a da hd δ (fun i j => (hadj i j).2) inv hfa hne (cm Q true) (cm Q false) (cm_sum Q) (sq true) (sq false) dR
    (C ^ (k + 1)) ?_ ?_
  · have r := Rep.pow Q rc (4 * k + 4)
    rw [show 4 * k + 4 = 2 * (2 * k + 1) + 2 by ring, pow_add, hord, one_mul] at r
    have h := Rep.unique Q r (Rep.pow Q rc 2)
    rw [← pow_add, ← pow_add, show k + 1 + (k + 1) + (k + 1 + (k + 1)) = 2 * (2 * k + 1) + 2 by ring, h, pow_two]
  · intro i j
    have r := Rep.pow Q rc (2 * k + 1 + 1)
    rw [pow_succ c, ← hlong] at r
    have h := Rep.unique Q r (Rep.mul Q (rep_longest Q) rc)
    rw [← pow_add, show k + 1 + (k + 1) = 2 * k + 1 + 1 by ring, h, Matrix.mul_apply]
    simp [C, δ, Matrix.of_apply]

end Bridge

end HXPARAux

namespace HXDMCLAux

open F1 F16 F18 HXRF DIMC

open HXRF.U22iAux.Diagram

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (δ : Equiv.Perm Q.B)

private theorem adj_iff_ne_two {i j : Q.B} (hne : i ≠ j) :
    (coxeterGraph Q.M).Adj i j ↔ Q.M i j ≠ 2 := by
  exact ⟨fun h => (F19.Glue.coxeterGraph_adj_iff.mp h).2,fun h => F19.Glue.coxeterGraph_adj_iff.mpr ⟨hne,h⟩⟩

private theorem edge_pair {i j : Q.B} :
    (coxeterGraph Q.M).Adj i j ↔ i ≠ j ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := by
  constructor
  · intro h
    have hp := F9.Plane.cosMatrix_pos_of_adj Q.cs h
    rw [F9.Plane.cosMatrix_apply, ite_eq_right h.ne] at hp
    refine ⟨h.ne, ?_⟩
    unfold bf
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    linarith
  · rintro ⟨hn, hp⟩
    apply (adj_iff_ne_two Q hn).2
    intro he
    apply hp
    simp [bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, he, Real.cos_pi_div_two]

private theorem branch_degree {a : Q.B} (ha : Br Q a) :
    3 ≤ (dgNbrs (coxeterGraph Q.M) a).card := by
  classical
  have hs : {j | j ≠ a ∧ bf Q (simpleRoot a) (simpleRoot j) ≠ 0} =
      (↑(dgNbrs (coxeterGraph Q.M) a) : Set Q.B) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, dgNbrs, Finset.mem_filter, Finset.mem_univ,
      true_and, edge_pair, ne_comm]
  unfold Br at ha
  rw [hs, Set.ncard_coe_finset] at ha
  omega

private theorem nbr_card_perm (σ : Equiv.Perm Q.B) (hm : ∀ i j, Q.M (σ i) (σ j) = Q.M i j) (a : Q.B) :
    (dgNbrs (coxeterGraph Q.M) (σ a)).card = (dgNbrs (coxeterGraph Q.M) a).card := by
  classical
  suffices H : dgNbrs (coxeterGraph Q.M) (σ a) = (dgNbrs (coxeterGraph Q.M) a).image σ by
    rw [H,Finset.card_image_of_injective _ σ.injective]
  ext b
  obtain ⟨i,rfl⟩ := σ.surjective b
  simp only [dgNbrs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  have he : (∃ k, (coxeterGraph Q.M).Adj a k ∧ σ k = σ i) ↔ (coxeterGraph Q.M).Adj a i :=
    ⟨by rintro ⟨k,h,he⟩; exact σ.injective he ▸ h,fun h => ⟨i,h,rfl⟩⟩
  rw [he]
  by_cases h : a = i
  · subst i; exact ⟨fun h => ((coxeterGraph Q.M).ne_of_adj h rfl).elim,fun h => ((coxeterGraph Q.M).ne_of_adj h rfl).elim⟩
  · rw [adj_iff_ne_two Q (σ.injective.ne h),adj_iff_ne_two Q h,hm]

theorem order_even_of_branch {a : Q.B} (ha : Br Q a) : Q.chi.order % 2 = 0 := by
  have hb := branch_degree Q ha
  let σ := U01Aux.oppPerm Q
  have hm : ∀ i j, Q.M (σ i) (σ j) = Q.M i j := (F9.opp_univ_involutive Q.cs).2
  have hf : σ a = a := dgBranch_unique Q (by rw [nbr_card_perm Q σ hm]; exact hb) hb
  by_contra h
  have ho : Odd Q.chi.order := Nat.odd_iff.mpr (by omega)
  exact (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 ho a hf

theorem minusOne_of_oppTriv (h : OppTriv Q) : HasMinusOne Q := by
  refine ⟨longest Q.cs Set.univ, fun x => ?_⟩
  have he : U01Aux.oppPerm Q = 1 := Equiv.ext h
  have hh := U01Aux.grp_longest_comp_dlin_opp Q x
  rwa [he, show dlin Q 1 x = x by simp] at hh

theorem odd_half_of_oppTriv (hc : DKIT.DKIT_C) {a : Q.B} (ha : Br Q a)
    (h : OppTriv Q) : Q.chi.order / 2 % 2 = 1 := by
  have he := order_even_of_branch Q ha
  have hn := hc Q a ha (minusOne_of_oppTriv Q h)
  omega

theorem oppTriv_of_odd_half (kit : DKIT.DKIT_T) {a : Q.B} (ha : Br Q a)
    (hm : Q.chi.order / 2 % 2 = 1) : OppTriv Q :=
  HXPARAux.opp_trivial Q (kit Q).1 (kit Q).2.1 (kit Q).2.2.1 ((kit Q).2.2.2 a ha) a ha hm

end HXDMCLAux

theorem DMCL.unitProof_DMCL : DMCL.UNIT_DMCL := by
  intro kit hc Q a ha
  exact ⟨HXDMCLAux.order_even_of_branch Q ha, HXDMCLAux.odd_half_of_oppTriv Q hc ha,
    HXDMCLAux.oppTriv_of_odd_half Q kit ha⟩

namespace HXDSGNAux

open F1 F16 F18 HXRF DIMC DGRM DSGN

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

variable (Q : CoxFactor)

open Classical in
theorem gram_row (hd : DGRM_A) {b : Q.B} (hb : Br Q b) (i j : Q.B) :
    bf Q (simpleRoot i) (simpleRoot j) =
      (if i = j then 1 else if (Gr Q).Adj i j then -1 / 2 else 0) := by
  classical
  by_cases e : i = j
  · subst j
    simpa [bf] using F16.Glue.geometricForm_simpleRoot_self (M := Q.M) i
  by_cases h : (Gr Q).Adj i j
  · simpa [e, h] using ((hd Q).2.2.2 b hb).1 i j h
  · simp only [if_neg e, if_neg h]
    by_contra hn
    exact h ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl hn⟩)

theorem root_integral (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {x : Q.B →₀ ℝ}
    (hx : x ∈ roots Q.cs) :
    (∀ i, ∃ a : ℤ, 2 * bf Q (simpleRoot i) x = (a : ℝ)) ∧
    (∀ i, ∃ a : ℤ, x i = (a : ℝ)) := by
  classical
  have hC (i k : Q.B) : ∃ a : ℤ, 2 * bf Q (simpleRoot i) (simpleRoot k) = (a : ℝ) := by
    rw [gram_row Q hd hb]
    split_ifs
    · exact ⟨2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨w, k, rfl⟩ := hx
  obtain ⟨h₁,h₂⟩ := T6TWAux.integral_weight_translate Q hC (simpleRoot k) (fun i => hC i k) w
  refine ⟨h₁, fun i => ?_⟩
  obtain ⟨a,ha⟩ := h₂ i
  change ∃ a : ℤ, grp Q w (simpleRoot k) i = (a : ℝ)
  by_cases he : k = i
  · exact ⟨1 + a, by simpa [simpleRoot, Finsupp.single_apply, he] using ha⟩
  · exact ⟨a, by simpa [simpleRoot, Finsupp.single_apply, he] using ha⟩

theorem root_norm {x : Q.B →₀ ℝ} (hx : x ∈ roots Q.cs) : bf Q x x = 1 := by
  obtain ⟨v,l,e⟩ := hx
  rw [← e]
  exact (F16.Glue.geometricForm_geometricRepresentation Q.cs _ _ _).trans
    (F16.Glue.geometricForm_simpleRoot_self _)

theorem neg_simple_pair (hd : DGRM_A) {b i : Q.B} (hb : Br Q b) {x : Q.B →₀ ℝ}
    (hx : IsPosRoot Q x) (h : bf Q (simpleRoot i) x < 0) :
    bf Q (simpleRoot i) x = -1 / 2 := by
  obtain ⟨a,ha⟩ := (root_integral Q hd hb hx.1).1 i
  have ne : simpleRoot i + x ≠ 0 := by
    intro he
    have hi := DFunLike.congr_fun he i
    simp [simpleRoot] at hi
    linarith [hx.2 i]
  have hp := F16.Glue.geometricForm_pos Q.cs _ ne
  have hn := root_norm Q hx.1
  have hs := F16.Glue.geometricForm_comm (M := Q.M) x (simpleRoot i)
  unfold bf at *
  simp only [map_add, LinearMap.add_apply, F16.Glue.geometricForm_simpleRoot_self] at hp
  have lo : (-2 : ℝ) < a := by linarith
  have hi : (a : ℝ) < 0 := by linarith
  have lo' : (-2 : ℤ) < a := by exact_mod_cast lo
  have hi' : a < 0 := by exact_mod_cast hi
  have : a = -1 := by omega
  rw [this] at ha
  norm_num at ha
  linarith

open Classical in
theorem simple_pair_sum (hd : DGRM_A) {b : Q.B} (hb : Br Q b) (i : Q.B) (x : Q.B →₀ ℝ) :
    2 * bf Q (simpleRoot i) x =
      2 * x i - ∑ j ∈ Finset.univ.filter ((Gr Q).Adj i), x j := by
  classical
  have hex : ∑ j, x j • simpleRoot j = x :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr x
  conv_lhs => rw [← hex]
  simp only [bf, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_filter]
  have term (j : Q.B) :
      2 * (x j * bf Q (simpleRoot i) (simpleRoot j)) =
      (if j = i then 2 * x i else 0) - (if (Gr Q).Adj i j then x j else 0) := by
    rw [gram_row Q hd hb]
    by_cases e : i = j
    · subst j; simp
    · simp only [ite_eq_right e, ite_eq_right (Ne.symm e)]
      split_ifs <;> ring
  change (∑ j, 2 * (x j * bf Q (simpleRoot i) (simpleRoot j))) = _
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  simp

open Classical in
theorem sA_simple_apply (K : Set Q.B) (x : Q.B →₀ ℝ) (i : Q.B) :
    sA Q (simpleRoot '' K) x i =
      x i - (if i ∈ K then 2 * bf Q (simpleRoot i) x else 0) := by
  classical
  let S := K.toFinset
  have hS : simpleRoot '' K = (↑(S.image (simpleRoot : Q.B → Q.B →₀ ℝ)) : Set _) := by
    simp [S]
  unfold sA
  rw [hS, finsum_mem_coe_finset, Finset.sum_image (fun _ _ _ _ h => U01Aux.simpleRoot_inj Q h)]
  simp only [Finsupp.sub_apply, U01Aux.sum_simpleRoot_apply, S, Set.mem_toFinset]

theorem tau_fixed_simple {F : Refl} {A : Set Q.B} {i : Q.B} (hi : i ∈ A)
    (h : tau Q F A (simpleRoot i) = simpleRoot i) : opp Q.cs Set.univ i = i := by
  classical
  have e := DFunLike.congr_fun h i
  unfold tau at e
  rw [sA_simple_apply] at e
  by_contra hn
  simpa [hi, simpleRoot, Finsupp.mapDomain_single, Finsupp.single_apply, hn] using e

theorem diagram_eq : Gr Q = F16.coxeterGraph Q.M := by
  ext i j
  rw [DGRM.Gr, SimpleGraph.fromRel_adj]
  change _ ↔ (F19.coxeterGraph Q.M).Adj i j
  rw [F19.Glue.coxeterGraph_adj_iff]
  constructor
  · rintro ⟨hne,hm⟩
    refine ⟨hne, fun he => ?_⟩
    have hg : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
      F19.Glue.geometricForm_simpleRoot_of_eq_two he
    rcases hm with h | h
    · exact h hg
    · exact h ((F16.Glue.geometricForm_comm _ _).trans hg)
  · rintro ⟨hne,hm⟩
    refine ⟨hne,Or.inl ?_⟩
    have hg : bf Q (simpleRoot i) (simpleRoot j) ≤ -1 / 2 :=
      F19.Glue.geometricForm_simpleRoot_le_neg_half hne hm
    linarith

theorem support_connected {x : Q.B →₀ ℝ} (hx : IsPosRoot Q x) :
    ((Gr Q).induce {i | x i ≠ 0}).Connected := by
  rw [diagram_eq]
  exact F73.root_support_connected Q.cs _ hx.1

theorem unique_contact (hd : DGRM_A) {b k : Q.B} (hb : Br Q b) {x : Q.B →₀ ℝ}
    (hx : IsPosRoot Q x) (hk : x k = 0) (hneg : bf Q (simpleRoot k) x < 0) :
    ∃ l, (Gr Q).Adj k l ∧ x l = 1 ∧ ∀ j, (Gr Q).Adj k j → j ≠ l → x j = 0 := by
  classical
  let S := Finset.univ.filter ((Gr Q).Adj k)
  have mem (j) : j ∈ S ↔ (Gr Q).Adj k j := by simp [S]
  have hs : ∑ j ∈ S, x j = 1 := by
    have e := simple_pair_sum Q hd hb k x
    rw [neg_simple_pair Q hd hb hx hneg, hk] at e
    change _ = 2 * 0 - ∑ j ∈ S, x j at e
    linarith
  obtain ⟨l, hl, hp⟩ : ∃ l ∈ S, x l ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_zero hz] at hs
    norm_num at hs
  have hle : x l ≤ 1 := hs ▸ Finset.single_le_sum (fun j _ => hx.2 j) hl
  obtain ⟨a,ha⟩ := (root_integral Q hd hb hx.1).2 l
  have h₁ : 0 < (a : ℝ) := ha ▸ lt_of_le_of_ne (hx.2 l) (Ne.symm hp)
  have h₂ : (a : ℝ) ≤ 1 := ha ▸ hle
  have h₃ : 0 < a := by exact_mod_cast h₁
  have h₄ : a ≤ 1 := by exact_mod_cast h₂
  have he : a = 1 := by omega
  have hl1 : x l = 1 := by simpa [he] using ha
  refine ⟨l,(mem l).mp hl,hl1,?_⟩
  intro j hj hne
  have hh := Finset.sum_erase_add (s := S) (f := fun i => x i) hl
  have hj' : j ∈ S.erase l := Finset.mem_erase.mpr ⟨hne,(mem j).mpr hj⟩
  have hle' := Finset.single_le_sum (fun (i : Q.B) (_ : i ∈ S.erase l) => hx.2 i) hj'
  linarith [hx.2 j]

theorem no_four_cycle {k l : Q.B} {x y : Q.B →₀ ℝ} (hx : IsPosRoot Q x) (hy : IsPosRoot Q y)
    (hkl : bf Q (simpleRoot k) (simpleRoot l) = 0) (hxy : bf Q x y = 0)
    (hkx : bf Q (simpleRoot k) x ≤ -1/2) (hky : bf Q (simpleRoot k) y ≤ -1/2)
    (hlx : bf Q (simpleRoot l) x ≤ -1/2) (hly : bf Q (simpleRoot l) y ≤ -1/2) : False := by
  classical
  let v : Q.B →₀ ℝ := simpleRoot k + simpleRoot l + x + y
  have hn : v ≠ 0 := by
    intro h
    have e := DFunLike.congr_fun h k
    have np : 0 ≤ (simpleRoot l : Q.B →₀ ℝ) k := by
      by_cases h : l = k <;> simp [simpleRoot, Finsupp.single_apply,h]
    simp only [v,Finsupp.add_apply,Finsupp.zero_apply] at e
    have ek : (simpleRoot k : Q.B →₀ ℝ) k = 1 := by simp [simpleRoot]
    linarith [hx.2 k, hy.2 k]
  have hp := F16.Glue.geometricForm_pos Q.cs v hn
  have hc (u w : Q.B →₀ ℝ) := F16.Glue.geometricForm_comm (M := Q.M) u w
  have nx := root_norm Q hx.1
  have ny := root_norm Q hy.1
  unfold bf at *
  dsimp only [v] at hp
  simp only [map_add,LinearMap.add_apply,F16.Glue.geometricForm_simpleRoot_self] at hp
  linarith [hc (simpleRoot l) (simpleRoot k), hc x (simpleRoot k),hc x (simpleRoot l),
    hc y (simpleRoot k),hc y (simpleRoot l),hc y x]

open Classical in
theorem fixed_coordinate {F : Refl} {A : Set Q.B} {x : Q.B →₀ ℝ} (h : tau Q F A x = x)
    (i : Q.B) : x i = x (opp Q.cs Set.univ i) -
      (if K0 Q F i ∧ i ∉ A then 2 * bf Q (simpleRoot i) (Finsupp.mapDomain (opp Q.cs Set.univ) x)
       else 0) := by
  classical
  have e := (DFunLike.congr_fun h i).symm
  unfold tau at e
  rw [sA_simple_apply] at e
  have inv : Function.Involutive (opp Q.cs Set.univ) := (F9.opp_univ_involutive Q.cs).1
  have m := Finsupp.mapDomain_apply_of_injective inv.injective x (opp Q.cs Set.univ i)
  rw [inv i] at m
  simpa only [m, Set.mem_setOf_eq] using e

section Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

open Classical in
theorem leaf_budget (hc : G.Connected) (T B : Finset V)
    (ht : ∀ i ∈ T, (G.neighborSet i).ncard ≤ 1)
    (hb : ∀ i, (G.neighborSet i).ncard ≤ 2 + if i ∈ B then 1 else 0) : T.card ≤ 2 + B.card := by
  classical
  simp only [SimpleGraph.ncard_neighborSet] at ht hb
  have h (i : V) : G.degree i + (if i ∈ T then 1 else 0) ≤ 2 + (if i ∈ B then 1 else 0) := by
    specialize hb i
    by_cases e : i ∈ T
    · specialize ht i e
      simp [e]; split_ifs <;> omega
    · simpa [e] using hb
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have count (s : Finset V) : (∑ i : V, if i ∈ s then (1 : ℕ) else 0) = s.card := by
    rw [Finset.sum_boole]; simp
  simp only [Finset.sum_add_distrib, count, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hs
  have ec := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at ec
  change 2 * G.edgeFinset.card + T.card ≤ Fintype.card V * 2 + B.card at hs
  omega

open Classical in
theorem induced_degree (S : Set V) (i : S) :
    (G.induce S).degree i = (G.neighborFinset i ∩ S.toFinset).card := by
  classical
  rw [← G.map_neighborFinset_induce i, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

open Classical in
theorem fork_inside (b : V) (h3 : G.degree b ≤ 3)
    (h2 : ∀ j, j ≠ b → G.degree j ≤ 2)
    (S : Set V) (hS : (G.induce S).Connected) (T : Finset S) (ht : T.card = 3)
    (hT : ∀ j ∈ T, ((G.induce S).neighborSet j).ncard ≤ 1) :
    b ∈ S ∧ ∀ c, G.Adj b c → c ∈ S := by
  classical
  have le (i : S) : (G.induce S).degree i ≤ G.degree i.val := by
    rw [induced_degree, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  obtain ⟨i, hi⟩ : ∃ i : S, 3 ≤ (G.induce S).degree i := by
    by_contra! hz
    have e := leaf_budget (G.induce S) hS T ∅ hT (fun j => by
      simp only [Finset.notMem_empty, ite_false, Nat.add_zero]
      simpa only [← SimpleGraph.ncard_neighborSet] using Nat.le_of_lt_succ (hz j))
    simp [ht] at e
  have ei : (i : V) = b := by
    by_contra h
    have hle := (le i).trans (h2 i h)
    omega
  have es : G.neighborFinset i ∩ S.toFinset = G.neighborFinset i := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [G.card_neighborFinset_eq_degree, ← induced_degree]
    exact le_trans (by rw [ei]; exact h3) hi
  refine ⟨ei ▸ i.property, fun c hbc => ?_⟩
  have hj : c ∈ G.neighborFinset (i : V) := (G.mem_neighborFinset _ _).mpr (ei ▸ hbc)
  rw [← es] at hj
  simpa using (Finset.mem_inter.mp hj).2

open Classical in
theorem branch_leaf_in_three (b c : V) (h3 : G.degree b ≤ 3)
    (h2 : ∀ j, j ≠ b → G.degree j ≤ 2)
    (hbc : G.Adj b c) (hc : G.degree c ≤ 1)
    (S : Set V) (hS : (G.induce S).Connected) (T : Finset S) (ht : T.card = 3)
    (hT : ∀ j ∈ T, ((G.induce S).neighborSet j).ncard ≤ 1) :
    ∃ j ∈ T, (j : V) = c := by
  classical
  have hin := fork_inside G b h3 h2 S hS T ht hT
  let i : S := ⟨b,hin.1⟩
  have ei : (i : V) = b := rfl
  have le (v : S) : (G.induce S).degree v ≤ G.degree v.val := by
    rw [induced_degree, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hcs := hin.2 _ hbc
  let j : S := ⟨c,hcs⟩
  refine ⟨j,?_,rfl⟩
  by_contra hn
  have bound (k : S) : (G.induce S).degree k ≤ 2 + if k ∈ ({i} : Finset S) then 1 else 0 := by
    by_cases e : k = i
    · subst k; simpa using ((le i).trans (by rw [ei]; exact h3 : G.degree (i : V) ≤ 3))
    · have hne : (k : V) ≠ b := fun h => e (Subtype.ext (h.trans ei.symm))
      simpa [e] using (le k).trans (h2 k hne)
  have e := leaf_budget (G.induce S) hS (insert j T) {i}
    (by intro v hv; rcases Finset.mem_insert.mp hv with h | h
        · subst v; simpa only [← SimpleGraph.ncard_neighborSet] using (le j).trans hc
        · exact hT _ h) (by simpa only [← SimpleGraph.ncard_neighborSet] using bound)
  simp [hn, ht] at e

theorem connected_attach (S T : Set V) (hS : (G.induce S).Connected)
    (contact : ∀ v ∈ T, ∃ l ∈ S, G.Adj v l) : (G.induce (S ∪ T)).Connected := by
  let inc : (G.induce S) →g (G.induce (S ∪ T)) :=
    { toFun := fun v => ⟨v, Or.inl v.property⟩, map_rel' := fun h => h }
  obtain ⟨a⟩ := hS.nonempty
  have reach (v : ↥(S ∪ T)) : (G.induce (S ∪ T)).Reachable (inc a) v := by
    rcases v.property with hv | hv
    · exact (hS.preconnected a ⟨v,hv⟩).map inc
    · obtain ⟨l,hl,hadj⟩ := contact _ hv
      have edge : (G.induce (S ∪ T)).Adj (inc ⟨l,hl⟩) v := hadj.symm
      exact ((hS.preconnected a ⟨l,hl⟩).map inc).trans edge.reachable
  exact { preconnected := fun u v => (reach u).symm.trans (reach v), nonempty := ⟨inc a⟩ }

end Graph

section FixedTree

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem fixed_on_path (ha : G.IsAcyclic) (f : G →g G) (hf : Function.Injective f)
    {u v : V} (hu : f u = u) (hv : f v = v) (p : G.Walk u v) (hp : p.IsPath) :
    ∀ j ∈ p.support, f j = j := by
  have hq : ((p.map f).copy hu hv).IsPath :=
    ((p.map f).isPath_copy hu hv).mpr (hp.map hf)
  have eq : (p.map f).copy hu hv = p := congrArg Subtype.val
    ((ha.subsingleton_path u v).elim ⟨_,hq⟩ ⟨_,hp⟩)
  have es := congrArg SimpleGraph.Walk.support eq
  rw [SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_map] at es
  have step (l : List V) (he : l.map f = l) : ∀ j ∈ l, f j = j := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.cons.injEq] at he
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact he.1
      · exact ih he.2 j h
  exact step _ es

theorem fixed_inter_connected (ha : G.IsAcyclic) (f : G →g G) (hf : Function.Injective f)
    (S : Set V) (hc : (G.induce S).Connected) (hne : (S ∩ {j | f j = j}).Nonempty) :
    (G.induce (S ∩ {j | f j = j})).Connected := by
  classical
  refine { preconnected := ?_, nonempty := hne.to_subtype }
  rintro ⟨u,hu,fu⟩ ⟨v,hv,fv⟩
  obtain ⟨q,hq⟩ := hc.exists_isPath ⟨u,hu⟩ ⟨v,hv⟩
  let emb : (G.induce S) ↪g G := SimpleGraph.Embedding.induce S
  let p := q.map emb.toHom
  have hp : p.IsPath := hq.map emb.injective
  have e := fixed_on_path ha f hf fu fv p hp
  refine ⟨p.induce (S ∩ {j | f j = j}) fun j hj => ⟨?_,e _ hj⟩⟩
  change j ∈ (q.map emb.toHom).support at hj
  rw [SimpleGraph.Walk.support_map,List.mem_map] at hj
  obtain ⟨j,_,rfl⟩ := hj
  exact j.property

open Classical in
theorem propagate_fixed (hg : G.Connected) (b : V) (hd : ∀ i, i ≠ b → G.degree i ≤ 2)
    (f : G →g G) (hf : Function.Injective f) (hb : f b = b) (hnb : ∀ j, G.Adj b j → f j = j) :
    ∀ j, f j = j := by
  classical
  let P (j : V) := f j = j ∧ ∀ i, G.Adj j i → f i = i
  have start : P b := ⟨hb,hnb⟩
  have step (u v : V) (huv : G.Adj u v) (hu : P u) : P v := by
    by_cases he : v = b
    · exact he ▸ start
    have fv := hu.2 v huv
    refine ⟨fv,?_⟩
    intro i hi
    by_cases ei : i = u
    · exact ei ▸ hu.1
    by_contra hfi
    have en : f i ≠ u := fun h => ei (hf (h.trans hu.1.symm))
    have adj := f.map_rel hi
    rw [fv] at adj
    have sub : ({f i, i, u} : Finset V) ⊆ G.neighborFinset v := by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr adj
      · exact (G.mem_neighborFinset _ _).mpr hi
      · exact (G.mem_neighborFinset _ _).mpr huv.symm
    have h := (Finset.card_le_card sub).trans (hd v he)
    simp [hfi,en,ei] at h
  have walk {u v : V} (p : G.Walk u v) : P u → P v := by
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hu => ih (step _ _ h hu)
  exact fun j => (walk (hg.preconnected b j).some start).1

end FixedTree

theorem br_iff {i : Q.B} : Br Q i ↔ ((Gr Q).neighborSet i).ncard = 3 := by
  have e : {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0} = (Gr Q).neighborSet i := by
    ext j
    change (j ≠ i ∧ _) ↔ (Gr Q).Adj i j
    rw [Gr, SimpleGraph.fromRel_adj]
    have h := F16.Glue.geometricForm_comm (M := Q.M) (simpleRoot i) (simpleRoot j)
    change bf Q (simpleRoot i) (simpleRoot j) = bf Q (simpleRoot j) (simpleRoot i) at h
    rw [ne_comm (a := j) (b := i), ← h, or_self]
  unfold Br; rw [e]

theorem K0_independent {F : Refl} {i j : Q.B} (hi : K0 Q F i) (hj : K0 Q F j) :
    ¬ (Gr Q).Adj i j := by
  intro hadj
  rw [diagram_eq] at hadj
  have hne := F16.Glue.colour_ne_of_adj Q.chi hadj
  rcases hi with ⟨ht,hi⟩ | ⟨ht,hi⟩ <;> rcases hj with ⟨hu,hj⟩ | ⟨hu,hj⟩
  · unfold InJ at hi hj
    cases F <;> cases e₁ : Q.chi.colour i <;> cases e₂ : Q.chi.colour j <;> simp_all
  · contradiction
  · contradiction
  · exact hne (hi.trans hj.symm)

noncomputable def oppHom : (Gr Q) →g (Gr Q) where
  toFun := opp Q.cs Set.univ
  map_rel' := by
    intro i j h
    rw [diagram_eq] at h ⊢
    change (F19.coxeterGraph Q.M).Adj i j at h
    change (F19.coxeterGraph Q.M).Adj (opp Q.cs Set.univ i) (opp Q.cs Set.univ j)
    obtain ⟨hne,hm⟩ := F19.Glue.coxeterGraph_adj_iff.mp h
    have inv : Function.Involutive (opp Q.cs Set.univ) := (F9.opp_univ_involutive Q.cs).1
    have mat : Q.M (opp Q.cs Set.univ i) (opp Q.cs Set.univ j) = Q.M i j :=
      (F9.opp_univ_involutive Q.cs).2 i j
    exact F19.Glue.coxeterGraph_adj_iff.mpr ⟨inv.injective.ne hne, mat ▸ hm⟩

open Classical in
theorem three_simple_arms (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl}
    (k : Fin 3 → Q.B) (hk : Function.Injective k) (hK : ∀ t, K0 Q F (k t)) {x : Q.B →₀ ℝ}
    (hx : IsPosRoot Q x) (hz : ∀ t, x (k t) = 0) (hn : ∀ t, bf Q (simpleRoot (k t)) x < 0) :
    (∀ t, opp Q.cs Set.univ (k t) = k t) →
    OppTriv Q ∧ ∃ c, (Gr Q).Adj b c ∧ K0 Q F c := by
  classical
  intro kfix
  let S : Set Q.B := {j | x j ≠ 0}
  let H := S ∪ Set.range k
  let G := Gr Q
  have contact := fun t => unique_contact Q hd hb hx (hz t) (hn t)
  have hconn : (G.induce H).Connected := by
    apply connected_attach _ _ _ (support_connected Q hx)
    rintro _ ⟨t,rfl⟩
    obtain ⟨l,hl,he,_⟩ := contact t
    exact ⟨l,by change x l ≠ 0; rw [he]; norm_num,hl⟩
  let f (t : Fin 3) : H := ⟨k t,Or.inr ⟨t,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => hk (congrArg Subtype.val h)
  let T := Finset.univ.image f
  have ht : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hf]
  have uniq (t : Fin 3) : ∃ l, ∀ j ∈ H, G.Adj (k t) j → j = l := by
    obtain ⟨l,hl,hel,only⟩ := contact t
    refine ⟨l,fun j hj he => ?_⟩
    rcases hj with hv | ⟨u,rfl⟩
    · by_contra h; exact hv (only _ he h)
    · exact (K0_independent Q (hK t) (hK u) he).elim
  have hT (a : H) (ha : a ∈ T) : ((G.induce H).neighborSet a).ncard ≤ 1 := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,hl⟩ := uniq t
    rw [Set.ncard_le_one]
    exact fun j hj j' hj' => Subtype.ext ((hl j j.property hj).trans (hl j' j'.property hj').symm)
  have bound (i : Q.B) : G.degree i ≤ 3 := by simpa [G] using (hd Q).2.1 i
  have off (i : Q.B) (hi : i ≠ b) : G.degree i ≤ 2 := by
    have hn : G.degree i ≠ 3 := by
      intro h
      exact hi ((hd Q).2.2.1 _ _ ((br_iff Q).2 (by simpa [G] using h)) hb)
    have := bound i
    omega
  obtain ⟨c,bc,only⟩ := ((hd Q).2.2.2 b hb).2
  have ec : G.degree c ≤ 1 := by
    have sub : G.neighborFinset c ⊆ {b} := fun j hj => Finset.mem_singleton.mpr (only _ ((G.mem_neighborFinset _ _).mp hj))
    exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton b)
  constructor
  · let d := oppHom Q
    have hinj : Function.Injective d := (F9.opp_univ_involutive Q.cs).1.injective
    let U := H ∩ {j | d j = j}
    let g (t : Fin 3) : U := ⟨k t, (f t).property, kfix t⟩
    let R := Finset.univ.image g
    have hgi : Function.Injective g := fun _ _ h => hk (congrArg Subtype.val h)
    have hr : R.card = 3 := by simp [R,Finset.card_image_of_injective _ hgi]
    have cu : (G.induce U).Connected := fixed_inter_connected (hd Q).1.isAcyclic d hinj H hconn
      ⟨k 0,(g 0).property⟩
    have cap (v : U) (hv : v ∈ R) : ((G.induce U).neighborSet v).ncard ≤ 1 := by
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨l,hl⟩ := uniq t
      rw [Set.ncard_le_one]
      exact fun j hj j' hj' => Subtype.ext ((hl j j.property.1 hj).trans (hl j' j'.property.1 hj').symm)
    have hfork := fork_inside G b (bound b) off U cu R hr cap
    exact propagate_fixed (hd Q).1.connected b off d hinj hfork.1.2 (fun _ h => (hfork.2 _ h).2)
  obtain ⟨a,hat,ha⟩ := branch_leaf_in_three G b c (bound b) off bc ec H hconn T ht hT
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hat
  exact ⟨c,bc, ha ▸ hK t⟩

theorem nonsimple_sign (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl}
    {A : Set Q.B} (hA : ∀ i ∈ A, K0 Q F i)
    {y : Q.B →₀ ℝ} {z : Fin 3 → Q.B →₀ ℝ} (hy : IsPosRoot Q y)
    (hn : ∀ t, bf Q y (z t) < 0) (horth : ∀ s t, s ≠ t → bf Q (z s) (z t) = 0)
    (hfixed : ∀ t, tau Q F A (z t) = z t) (hz : ∀ i ∈ A, y ≠ simpleRoot i → y i = 0)
    (hxor : ∀ t, (∃ i ∈ A, y = simpleRoot i) ↔ ¬ ∃ i ∈ A, z t = simpleRoot i)
    (h : ¬ ∃ i ∈ A, y = simpleRoot i) : InJ Q F b := by
  classical
  have ex (t) : ∃ i ∈ A, z t = simpleRoot i := by
    by_contra hn
    exact h ((hxor t).2 hn)
  choose k hk he using ex
  have hi : Function.Injective k := by
    intro s t eq
    by_contra H
    have e := horth s t H
    rw [he s,he t,eq] at e
    simpa [bf,F16.Glue.geometricForm_simpleRoot_self] using e
  obtain ⟨ho,c,bc,hc⟩ := three_simple_arms Q hd hb k hi (fun t => hA _ (hk t)) hy
    (fun t => hz _ (hk t) (fun e => h ⟨_,hk t,e⟩))
    (fun t => by rw [← he t]; exact (F16.Glue.geometricForm_comm _ _).trans_lt (hn t))
    (fun t => tau_fixed_simple Q (hk t) (he t ▸ hfixed t))
  by_contra hnb
  exact K0_independent Q (Or.inl ⟨ho,hnb⟩) hc bc

noncomputable def supportVector (S : Finset Q.B) : Q.B →₀ ℝ := ∑ j ∈ S, simpleRoot j

open Classical in
theorem supportVector_apply (S : Finset Q.B) (i : Q.B) :
    supportVector Q S i = if i ∈ S then 1 else 0 := by
  simpa [supportVector] using U01Aux.sum_simpleRoot_apply Q (fun _ => 1) S i

open Classical in
theorem supportVector_row (hd : DGRM_A) {b : Q.B} (hb : Br Q b) (S : Finset Q.B) (i : Q.B) :
    2 * bf Q (simpleRoot i) (supportVector Q S) =
    2 * (if i ∈ S then 1 else 0) - ((S.filter ((Gr Q).Adj i)).card : ℝ) := by
  classical
  rw [simple_pair_sum Q hd hb]
  simp_rw [supportVector_apply]
  rw [Finset.sum_boole]
  have eq : (Finset.univ.filter ((Gr Q).Adj i)).filter (· ∈ S) = S.filter ((Gr Q).Adj i) := by
    ext j
    simp [and_comm]
  rw [eq]

theorem supportVector_norm_integral (hd : DGRM_A) {b : Q.B} (hb : Br Q b) (S : Finset Q.B) :
    ∃ n : ℤ, bf Q (supportVector Q S) (supportVector Q S) = (n : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [supportVector,bf]⟩
  | @insert i S hi ih =>
    obtain ⟨n,hn⟩ := ih
    have hp := supportVector_row Q hd hb S i
    rw [if_neg hi] at hp
    have add : supportVector Q (insert i S) = simpleRoot i + supportVector Q S := by
      simp [supportVector,hi]
    refine ⟨1 + n - (S.filter ((Gr Q).Adj i)).card,?_⟩
    rw [add]
    have hs := F16.Glue.geometricForm_comm (M := Q.M) (supportVector Q S) (simpleRoot i)
    unfold bf at *
    simp only [map_add,LinearMap.add_apply,F16.Glue.geometricForm_simpleRoot_self,
      Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one]
    linarith

open Classical in
theorem path_coefficients (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {x : Q.B →₀ ℝ} (hx : IsPosRoot Q x)
    (hdeg : ∀ i ∈ x.support, (x.support.filter ((Gr Q).Adj i)).card ≤ 2) :
    x = supportVector Q x.support := by
  classical
  let u := supportVector Q x.support
  have ne : u ≠ 0 := by
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (F16.Glue.root_ne_zero Q.cs hx.1)
    intro e
    have hh := DFunLike.congr_fun e i
    simpa [u,supportVector_apply,hi] using hh
  have un : 1 ≤ bf Q u u := by
    obtain ⟨n,hn⟩ := supportVector_norm_integral Q hd hb x.support
    have pos := F16.Glue.geometricForm_pos Q.cs u ne
    change 0 < bf Q u u at pos
    change bf Q u u = _ at hn
    rw [hn] at pos ⊢
    have hpos : 0 < n := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ n by omega)
  have diff (i : Q.B) : 0 ≤ (x-u) i := by
    simp only [Finsupp.sub_apply,u,supportVector_apply]
    by_cases h : i ∈ x.support
    · rw [if_pos h]
      obtain ⟨n,hn⟩ := (root_integral Q hd hb hx.1).2 i
      have hp : 0 < (n : ℝ) := hn ▸ lt_of_le_of_ne (hx.2 i) (Ne.symm (Finsupp.mem_support_iff.mp h))
      have hn' : 0 < n := by exact_mod_cast hp
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    · rw [if_neg h]; linarith [hx.2 i]
  have cross : 0 ≤ bf Q (x-u) u := by
    rw [bf,U01Aux.form_eq_sum16]
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (diff i)
    have his : i ∈ x.support := by
      by_contra h
      have eq : x i = 0 := Finsupp.notMem_support_iff.mp h
      have hh := Finsupp.mem_support_iff.mp hi
      simp [Finsupp.sub_apply,u,supportVector_apply,h,eq] at hh
    have hh := supportVector_row Q hd hb x.support i
    rw [if_pos his] at hh
    have hc : ((x.support.filter ((Gr Q).Adj i)).card : ℝ) ≤ 2 := by exact_mod_cast hdeg i his
    change 0 ≤ bf Q (simpleRoot i) (supportVector Q x.support)
    linarith
  by_contra hn
  have hdif : x-u ≠ 0 := sub_ne_zero.mpr hn
  have hp := F16.Glue.geometricForm_pos Q.cs (x-u) hdif
  have nx := root_norm Q hx.1
  have sym := F16.Glue.geometricForm_comm (M := Q.M) x u
  unfold bf at *
  simp only [map_sub,LinearMap.sub_apply] at hp cross
  linarith

section Parity

variable {V : Type*} [DecidableEq V]

theorem moved_sum_even (f : V → V) (inv : Function.Involutive f) (v : V → ℤ) (s : Finset V)
    (closed : ∀ i ∈ s, f i ∈ s) (moved : ∀ i ∈ s, f i ≠ i)
    (same : ∀ i ∈ s, v (f i) = v i) : (∑ i ∈ s, v i) % 2 = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have hj := closed i hi
    have hne := moved i hi
    let t := (s.erase i).erase (f i)
    have sub : t ⊆ s := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
    have hlt : t ⊂ s := lt_of_le_of_lt (Finset.erase_subset ..) (Finset.erase_ssubset hi)
    have hc (j) (hj' : j ∈ t) : f j ∈ t := by
      rcases Finset.mem_erase.mp hj' with ⟨h₁,h₂⟩
      rcases Finset.mem_erase.mp h₂ with ⟨h₃,h₄⟩
      exact Finset.mem_erase.mpr ⟨inv.injective.ne h₃, Finset.mem_erase.mpr
        ⟨fun e => h₁ ((inv j).symm.trans (congrArg f e)), closed j h₄⟩⟩
    have he := ih t hlt hc (fun j h => moved _ (sub h)) (fun j h => same _ (sub h))
    have hj' : f i ∈ s.erase i := Finset.mem_erase.mpr ⟨hne,hj⟩
    have e₁ := Finset.sum_erase_add (f := v) (s := s) hi
    have e₂ := Finset.sum_erase_add (f := v) (s := s.erase i) hj'
    change (∑ j ∈ t, v j) + _ = _ at e₂
    have := same i hi
    omega

open Classical in
theorem parity_neighbors (f : V → V) (inv : Function.Involutive f) (v : V → ℤ)
    (s : Finset V) (closed : ∀ i ∈ s, f i ∈ s) (same : ∀ i ∈ s, v (f i) = v i)
    (he : (∑ i ∈ s, v i) % 2 = 0) (cap : (s.filter (fun i => f i = i)).card ≤ 2)
    (l : V) (hl : l ∈ s) (fl : f l = l) (ol : v l % 2 = 1) :
    (s.filter (fun i => f i = i)).card = 2 ∧ ∀ i ∈ s, f i = i → v i % 2 = 1 := by
  classical
  let t := s.filter (fun i => f i = i)
  let m := s.filter (fun i => f i ≠ i)
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun i => f i = i) v
  have em : (∑ i ∈ m, v i) % 2 = 0 := by
    apply moved_sum_even f inv v
    · intro i hi
      obtain ⟨his,hmi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨closed _ his, by simpa [inv i, eq_comm] using hmi⟩
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    · exact fun i hi => same _ (Finset.mem_filter.mp hi).1
  change (∑ i ∈ t, v i) + (∑ i ∈ m, v i) = _ at hsum
  have lt' : l ∈ t := Finset.mem_filter.mpr ⟨hl,fl⟩
  have ht : ∃ j ∈ t.erase l, True := by
    by_contra! h
    have hz : t.erase l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => h j hj)
    have ht := Finset.sum_erase_add (s := t) (f := v) lt'
    rw [hz,Finset.sum_empty,zero_add] at ht
    omega
  obtain ⟨j,hj,_⟩ := ht
  obtain ⟨hne,hjt⟩ := Finset.mem_erase.mp hj
  have sub : ({j,l} : Finset V) ⊆ t := Finset.insert_subset hjt (Finset.singleton_subset_iff.mpr lt')
  have eq : ({j,l} : Finset V) = t := Finset.eq_of_subset_of_card_le sub (by simpa [hne] using cap)
  change t.card = 2 ∧ _
  have hs' : ∑ i ∈ t, v i = v j + v l := by rw [← eq]; simp [hne]
  refine ⟨by rw [← eq]; simp [hne],?_⟩
  intro i hi hfi
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi,hfi⟩
  rw [← eq] at hit
  rcases Finset.mem_insert.mp hit with rfl | h
  · omega
  · rwa [Finset.mem_singleton.mp h]

end Parity

open Classical in
noncomputable def neighbors (i : Q.B) : Finset Q.B := Finset.univ.filter ((Gr Q).Adj i)

@[simp] theorem mem_neighbors {i j : Q.B} : j ∈ neighbors Q i ↔ (Gr Q).Adj i j := by
  classical
  simp [neighbors]

theorem card_neighbors (i : Q.B) : (neighbors Q i).card = ((Gr Q).neighborSet i).ncard := by
  have e : (↑(neighbors Q i) : Set Q.B) = (Gr Q).neighborSet i := by ext; exact mem_neighbors Q
  rw [← e,Set.ncard_coe_finset]

theorem degree_bounds (hd : DGRM_A) {b : Q.B} (hb : Br Q b) :
    (∀ i, (neighbors Q i).card ≤ 3) ∧ ∀ i, i ≠ b → (neighbors Q i).card ≤ 2 := by
  refine ⟨fun i => by rw [card_neighbors]; exact (hd Q).2.1 i,?_⟩
  intro i hi
  rw [card_neighbors]
  have ne : ((Gr Q).neighborSet i).ncard ≠ 3 := fun h => hi ((hd Q).2.2.1 _ _ ((br_iff Q).mpr h) hb)
  have := (hd Q).2.1 i
  omega

open Classical in
noncomputable def fixedNeighbors (i : Q.B) : Finset Q.B :=
  (neighbors Q i).filter (fun j => opp Q.cs Set.univ j = j)

@[simp] theorem mem_fixedNeighbors {i j : Q.B} : j ∈ fixedNeighbors Q i ↔
    (Gr Q).Adj i j ∧ opp Q.cs Set.univ j = j := by classical simp [fixedNeighbors]

theorem fixed_branch_degree (hd : DGRM_A) {b : Q.B} (hb : Br Q b) (ho : ¬ OppTriv Q)
    (fb : opp Q.cs Set.univ b = b) : (fixedNeighbors Q b).card ≤ 1 := by
  classical
  let d := oppHom Q
  have inv : Function.Involutive d := (F9.opp_univ_involutive Q.cs).1
  obtain ⟨i,hi,hm⟩ : ∃ i, (Gr Q).Adj b i ∧ d i ≠ i := by
    by_contra! hall
    apply ho
    exact propagate_fixed (hd Q).1.connected b (fun j hj => by
      simpa only [card_neighbors,SimpleGraph.ncard_neighborSet] using (degree_bounds Q hd hb).2 j hj)
      d inv.injective fb hall
  have adj := d.map_rel hi
  change (Gr Q).Adj (opp Q.cs Set.univ b) (d i) at adj
  rw [fb] at adj
  let R := fixedNeighbors Q b
  have h₁ : i ∉ R := fun h => hm ((mem_fixedNeighbors Q).mp h).2
  have h₂ : d i ∉ R := by
    intro he
    have h := ((mem_fixedNeighbors Q).mp he).2
    change d (d i) = d i at h
    exact hm ((inv i).symm.trans h).symm
  have sub : insert i (insert (d i) R) ⊆ neighbors Q b := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (mem_neighbors Q).mpr hi
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (mem_neighbors Q).mpr adj
    exact Finset.mem_of_mem_filter _ hj
  have hle := (Finset.card_le_card sub).trans ((degree_bounds Q hd hb).1 b)
  simp [Ne.symm hm,h₁,h₂] at hle
  change R.card ≤ 1
  omega

theorem fixed_class_degree (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl}
    (black : InJ Q F b) {k : Q.B} (hk : K0 Q F k) (fk : opp Q.cs Set.univ k = k) :
    (fixedNeighbors Q k).card ≤ 2 := by
  by_cases eq : k = b
  · subst k
    have hn : ¬ OppTriv Q := fun ho => hk.elim (fun h => h.2 black) (fun h => h.1 ho)
    exact (fixed_branch_degree Q hd hb hn fk).trans (by decide)
  · exact (Finset.card_le_card (Finset.filter_subset ..)).trans ((degree_bounds Q hd hb).2 k eq)

theorem fixed_off_class {F : Refl} {A : Set Q.B} {x : Q.B →₀ ℝ} (h : tau Q F A x = x)
    {i : Q.B} (hi : ¬ K0 Q F i) : x (opp Q.cs Set.univ i) = x i := by
  simpa [hi] using (fixed_coordinate Q h i).symm

theorem complementary_class {F : Refl} {i j : Q.B} (hi : ¬ K0 Q F i) (hij : (Gr Q).Adj i j) :
    K0 Q F j := by
  rw [diagram_eq] at hij
  have h := F16.Glue.colour_ne_of_adj Q.chi hij
  unfold K0 InJ at *
  by_cases ho : OppTriv Q <;> cases F <;> cases h₁ : Q.chi.colour i <;>
    cases h₂ : Q.chi.colour j <;> simp_all

theorem neighbor_sum (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    {x : Q.B →₀ ℝ} (h : tau Q F A x = x) {k : Q.B} (hk : K0 Q F k) (ha : k ∉ A)
    (fk : opp Q.cs Set.univ k = k) (v : Q.B → ℤ) (hv : ∀ i, x i = (v i : ℝ)) :
    (∑ j ∈ neighbors Q k, v j) = 2 * v k := by
  classical
  let d := opp Q.cs Set.univ
  have inv : Function.Involutive d := (F9.opp_univ_involutive Q.cs).1
  let x' := Finsupp.mapDomain d x
  have coeff (i : Q.B) : x' i = x (d i) := by
    simpa only [inv i] using Finsupp.mapDomain_apply_of_injective inv.injective x (d i)
  have ek := fixed_coordinate Q h k
  simp only [hk,ha,and_self,ite_true,fk] at ek
  change x k = x k - 2 * bf Q (simpleRoot k) x' at ek
  have eq := simple_pair_sum Q hd hb k x'
  change _ = 2 * x' k - ∑ j ∈ neighbors Q k, x' j at eq
  rw [coeff k,show d k = k from fk] at eq
  have sum : ∑ j ∈ neighbors Q k, x' j = ∑ j ∈ neighbors Q k, (v j : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have nK : ¬ K0 Q F j := fun hjK => K0_independent Q hk hjK ((mem_neighbors Q).mp hj)
    exact (coeff j).trans ((fixed_off_class Q h nK).trans (hv j))
  rw [sum,hv k] at eq
  have he : (∑ j ∈ neighbors Q k, (v j : ℝ)) = 2 * (v k : ℝ) := by linarith
  exact_mod_cast he

/-- The fixed vertices reachable from the common point of contact without crossing A. -/
def Region (A : Set Q.B) (l i : Q.B) : Prop :=
  Relation.ReflTransGen (fun u v => (Gr Q).Adj u v ∧ v ∉ A ∧ opp Q.cs Set.univ v = v) l i

theorem region_data {A : Set Q.B} {k l : Q.B} (hl : l ∉ A) (fl : opp Q.cs Set.univ l = l)
    (fk : opp Q.cs Set.univ k = k) (hkl : (Gr Q).Adj k l) {i : Q.B} (h : Region Q A l i) :
    i ∉ A ∧ opp Q.cs Set.univ i = i ∧ ∃ p, (Gr Q).Adj i p ∧ opp Q.cs Set.univ p = p := by
  induction h with
  | refl => exact ⟨hl,fl,k,hkl.symm,fk⟩
  | tail _ edge ih => exact ⟨edge.2.1,edge.2.2,_,edge.1.symm,ih.2.1⟩

theorem region_step_parity (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    (black : InJ Q F b) {x : Q.B →₀ ℝ} (fix : tau Q F A x = x)
    (v : Q.B → ℤ) (hv : ∀ i, x i = (v i : ℝ)) {k l : Q.B}
    (hc : K0 Q F k) (ha : k ∉ A) (fk : opp Q.cs Set.univ k = k)
    (adj : (Gr Q).Adj k l) (fl : opp Q.cs Set.univ l = l) (ol : v l % 2 = 1) :
    (fixedNeighbors Q k).card = 2 ∧ ∀ j ∈ fixedNeighbors Q k, v j % 2 = 1 := by
  classical
  let d := oppHom Q
  have inv : Function.Involutive d := (F9.opp_univ_involutive Q.cs).1
  have closed (j) (hj : j ∈ neighbors Q k) : d j ∈ neighbors Q k := by
    apply (mem_neighbors Q).mpr
    have h := d.map_rel ((mem_neighbors Q).mp hj)
    rwa [show d k = k from fk] at h
  have same (j) (hj : j ∈ neighbors Q k) : v (d j) = v j := by
    have nK : ¬ K0 Q F j := fun hjK => K0_independent Q hc hjK ((mem_neighbors Q).mp hj)
    have eq := fixed_off_class Q fix nK
    rw [hv,hv] at eq
    exact_mod_cast eq
  have even := neighbor_sum Q hd hb fix hc ha fk v hv
  obtain ⟨e,p⟩ := parity_neighbors d inv v (neighbors Q k) closed same (by omega)
    (fixed_class_degree Q hd hb black hc fk) l ((mem_neighbors Q).mpr adj) fl ol
  exact ⟨e,fun j hj => p j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2⟩

theorem region_parity (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    (black : InJ Q F b) {k l : Q.B} (hc : K0 Q F k) (adj : (Gr Q).Adj k l)
    (fl : opp Q.cs Set.univ l = l) {x : Q.B →₀ ℝ} (fix : tau Q F A x = x)
    (v : Q.B → ℤ) (hv : ∀ i, x i = (v i : ℝ)) (one : x l = 1)
    {i : Q.B} (h : Region Q A l i) :
    (¬ K0 Q F i → v i % 2 = 1) ∧
    (K0 Q F i → (fixedNeighbors Q i).card = 2 ∧ ∀ j ∈ fixedNeighbors Q i, v j % 2 = 1) ∧
    opp Q.cs Set.univ i = i := by
  induction h with
  | refl =>
    have e : (v l : ℝ) = 1 := (hv l).symm.trans one
    have e' : v l = 1 := by exact_mod_cast e
    exact ⟨fun _ => by simp [e'],fun c => (K0_independent Q hc c adj).elim,fl⟩
  | @tail u i h e ih =>
    obtain ⟨a,ha,fi⟩ := e
    refine ⟨fun hi => ?_,fun hi => ?_,fi⟩
    · have cu := complementary_class Q hi a.symm
      exact (ih.2.1 cu).2 i ((mem_fixedNeighbors Q).mpr ⟨a,fi⟩)
    · have nu : ¬K0 Q F u := fun cu => K0_independent Q cu hi a
      exact region_step_parity Q hd hb black fix v hv hi ha fi a.symm ih.2.2 (ih.1 nu)

theorem region_positive (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    (black : InJ Q F b) {k l : Q.B} (hc : K0 Q F k) (adj : (Gr Q).Adj k l)
    (ha : l ∉ A) (fk : opp Q.cs Set.univ k = k) (fl : opp Q.cs Set.univ l = l)
    {x : Q.B →₀ ℝ} (hx : IsPosRoot Q x) (fix : tau Q F A x = x) (one : x l = 1)
    {i : Q.B} (h : Region Q A l i) : 0 < x i := by
  classical
  choose v hv using (root_integral Q hd hb hx.1).2
  have par := region_parity Q hd hb black hc adj fl fix v hv one h
  have nn (j : Q.B) : 0 ≤ v j := by have := hv j ▸ hx.2 j; exact_mod_cast this
  have oddpos (j) (hj : v j % 2 = 1) : 0 < v j := by have := nn j; omega
  have vp : 0 < v i := by
    by_cases K : K0 Q F i
    · obtain ⟨sz,allj⟩ := par.2.1 K
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (fixedNeighbors Q i).card by omega)
      have le := Finset.single_le_sum (f := v) (fun a (_ : a ∈ neighbors Q i) => nn a) (Finset.mem_filter.mp hj).1
      have data := region_data Q ha fl fk adj h
      have e := neighbor_sum Q hd hb fix K data.1 data.2.1 v hv
      have := oddpos _ (allj _ hj)
      omega
    · exact oddpos _ (par.1 K)
  rw [hv]
  exact_mod_cast vp

theorem region_branch_trivial (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    (black : InJ Q F b) {k l : Q.B} (hc : K0 Q F k) (adj : (Gr Q).Adj k l)
    (fl : opp Q.cs Set.univ l = l) {x : Q.B →₀ ℝ} (hx : IsPosRoot Q x)
    (fix : tau Q F A x = x) (one : x l = 1) (h : Region Q A l b) : OppTriv Q := by
  by_contra ho
  choose v hv using (root_integral Q hd hb hx.1).2
  have p := region_parity Q hd hb black hc adj fl fix v hv one h
  have e := (p.2.1 (Or.inr ⟨ho,black⟩)).1
  have := fixed_branch_degree Q hd hb ho p.2.2
  omega

theorem all_neighbors_fixed (hd : DGRM_A) {b : Q.B} (hb : Br Q b) (A : Set Q.B) {l k : Q.B}
    (ha : l ∉ A) (fl : opp Q.cs Set.univ l = l) (fk : opp Q.cs Set.univ k = k)
    (ak : (Gr Q).Adj k l) (bt : Region Q A l b → OppTriv Q)
    {i j : Q.B} (hi : Region Q A l i) (adj : (Gr Q).Adj i j) : opp Q.cs Set.univ j = j := by
  classical
  by_cases e : i = b
  · exact bt (e ▸ hi) j
  have data := region_data Q ha fl fk ak hi
  obtain ⟨p,ap,fp⟩ := data.2.2
  let d := oppHom Q
  have inv : Function.Involutive d := (F9.opp_univ_involutive Q.cs).1
  by_contra hn
  have jp : j ≠ p := fun ej => hn (ej ▸ fp)
  have dp : d j ≠ p := fun ej => jp (inv.injective (ej.trans fp.symm))
  have dj := d.map_rel adj
  rw [show d i = i from data.2.1] at dj
  have sub : ({d j,j,p} : Finset Q.B) ⊆ neighbors Q i := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact (mem_neighbors Q).mpr (by assumption)
  have hle := (Finset.card_le_card sub).trans ((degree_bounds Q hd hb).2 _ e)
  change d j ≠ j at hn
  simp [hn,dp,jp] at hle

theorem support_in_region (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {A : Set Q.B}
    {l k : Q.B} (ha : l ∉ A) (fl : opp Q.cs Set.univ l = l) (fk : opp Q.cs Set.univ k = k)
    (ak : (Gr Q).Adj k l) (bt : Region Q A l b → OppTriv Q)
    {x : Q.B →₀ ℝ} (hx : IsPosRoot Q x) (zero : ∀ j ∈ A, x j = 0) (one : x l = 1)
    {i : Q.B} (hi : i ∈ x.support) : Region Q A l i := by
  let S : Set Q.B := {j | x j ≠ 0}
  let start : S := ⟨l,by change x l ≠ 0; rw [one]; norm_num⟩
  have walk {u v : S} (p : ((Gr Q).induce S).Walk u v) : Region Q A l u → Region Q A l v := by
    induction p with
    | nil => exact id
    | @cons a j z h p ih =>
      intro hu
      exact ih (hu.tail ⟨h,fun ha => j.property (zero _ ha),all_neighbors_fixed Q hd hb A ha fl fk ak bt hu h⟩)
  exact walk ((support_connected Q hx).preconnected start ⟨i,Finsupp.mem_support_iff.mp hi⟩).some .refl

theorem shared_contact_impossible (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    (black : InJ Q F b) (hA : ∀ j ∈ A, K0 Q F j) {k l : Q.B} (ka : k ∈ A)
    (fk : opp Q.cs Set.univ k = k) (fl : opp Q.cs Set.univ l = l) (adj : (Gr Q).Adj k l)
    {x y : Q.B →₀ ℝ} (hx : IsPosRoot Q x) (hy : IsPosRoot Q y)
    (fx : tau Q F A x = x) (fy : tau Q F A y = y)
    (zx : ∀ j ∈ A, x j = 0) (zy : ∀ j ∈ A, y j = 0) (oneX : x l = 1) (oneY : y l = 1)
    (nx : bf Q (simpleRoot k) x < 0) (ny : bf Q (simpleRoot k) y < 0) (orth : bf Q x y = 0) : False := by
  classical
  have kc := hA k ka
  have la : l ∉ A := fun h => K0_independent Q kc (hA l h) adj
  have bt := region_branch_trivial Q hd hb black kc adj fl hx fx oneX
  have sx := fun i (h : i ∈ x.support) => support_in_region Q hd hb la fl fk adj bt hx zx oneX h
  have sy := fun i (h : i ∈ y.support) => support_in_region Q hd hb la fl fk adj bt hy zy oneY h
  have px := fun i (h : Region Q A l i) => region_positive Q hd hb black kc adj la fk fl hx fx oneX h
  have py := fun i (h : Region Q A l i) => region_positive Q hd hb black kc adj la fk fl hy fy oneY h
  have cut (reg : Region Q A l b) : (Gr Q).Adj b k := by
    have ho := bt reg
    have nb : ¬ K0 Q F b := fun h => h.elim (fun h => h.2 black) (fun h => h.1 ho)
    obtain ⟨c,ac,hc⟩ := ((hd Q).2.2.2 b hb).2
    have cc := complementary_class Q nb ac
    have nc : neighbors Q c = {b} := by
      ext j
      rw [mem_neighbors,Finset.mem_singleton]
      exact ⟨hc j,fun h => h ▸ ac.symm⟩
    have ca : c ∈ A := by
      by_contra h
      have r : Region Q A l c := reg.tail ⟨ac,h,ho c⟩
      choose v hv using (root_integral Q hd hb hx.1).2
      have e := ((region_parity Q hd hb black kc adj fl fx v hv oneX r).2.1 cc).1
      have bound : (fixedNeighbors Q c).card ≤ (neighbors Q c).card :=
        Finset.card_le_card (Finset.filter_subset ..)
      rw [nc,Finset.card_singleton,e] at bound
      omega
    by_cases eq : c = k
    · exact eq ▸ ac
    exfalso
    have pair (z : Q.B →₀ ℝ) (hp : IsPosRoot Q z) (zc : z c = 0) (pos : 0 < z b) :
        bf Q (simpleRoot c) z ≤ -1/2 := by
      have hh := simple_pair_sum Q hd hb c z
      change _ = 2 * z c - ∑ j ∈ neighbors Q c, z j at hh
      rw [nc,Finset.sum_singleton,zc] at hh
      exact (neg_simple_pair Q hd hb hp (by linarith : bf Q (simpleRoot c) z < 0)).le
    have zero : bf Q (simpleRoot k) (simpleRoot c) = 0 := by
      rw [gram_row Q hd hb]; simp [Ne.symm eq,K0_independent Q kc cc]
    exact no_four_cycle Q hx hy zero orth (neg_simple_pair Q hd hb hx nx).le
      (neg_simple_pair Q hd hb hy ny).le (pair x hx (zx c ca) (px b reg)) (pair y hy (zy c ca) (py b reg))
  have path (z : Q.B →₀ ℝ) (hp : IsPosRoot Q z) (zk : z k = 0)
      (sz : ∀ i ∈ z.support, Region Q A l i) : z = supportVector Q z.support := by
    apply path_coefficients Q hd hb hp
    intro i hi
    have sub : z.support.filter ((Gr Q).Adj i) ⊆ neighbors Q i :=
      fun j hj => (mem_neighbors Q).mpr (Finset.mem_filter.mp hj).2
    by_cases eq : i = b
    · subst i
      have sub' : z.support.filter ((Gr Q).Adj b) ⊆ (neighbors Q b).erase k := by
        intro j hj
        apply Finset.mem_erase.mpr
        refine ⟨?_,sub hj⟩
        rintro rfl
        exact (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1) zk
      have bound := Finset.card_le_card sub'
      rw [Finset.card_erase_of_mem ((mem_neighbors Q).mpr (cut (sz b hi)))] at bound
      have := (degree_bounds Q hd hb).1 b
      omega
    · exact (Finset.card_le_card sub).trans ((degree_bounds Q hd hb).2 i eq)
  have ss : x.support = y.support := by
    ext i
    exact ⟨fun h => Finsupp.mem_support_iff.mpr (ne_of_gt (py i (sx i h))),
      fun h => Finsupp.mem_support_iff.mpr (ne_of_gt (px i (sy i h)))⟩
  have he := (path x hx (zx k ka) sx).trans ((congrArg (supportVector Q) ss).trans (path y hy (zy k ka) sy).symm)
  rw [he,root_norm Q hy.1] at orth
  norm_num at orth

theorem simple_sign (hd : DGRM_A) {b : Q.B} (hb : Br Q b) {F : Refl} {A : Set Q.B}
    (hA : ∀ j ∈ A, K0 Q F j) {k : Q.B} (ka : k ∈ A) (fk : opp Q.cs Set.univ k = k)
    {z : Fin 3 → Q.B →₀ ℝ} (pos : ∀ t, IsPosRoot Q (z t)) (neg : ∀ t, bf Q (simpleRoot k) (z t) < 0)
    (orth : ∀ s t, s ≠ t → bf Q (z s) (z t) = 0) (fix : ∀ t, tau Q F A (z t) = z t)
    (zero : ∀ t, ∀ i ∈ A, z t i = 0) : ¬ InJ Q F b := by
  classical
  intro black
  choose l adj one un using fun t => unique_contact Q hd hb (pos t) (zero t k ka) (neg t)
  have fl (t) : opp Q.cs Set.univ (l t) = l t := by
    let d := oppHom Q
    have a := d.map_rel (adj t)
    rw [show d k = k from fk] at a
    have nK : ¬ K0 Q F (l t) := fun h => K0_independent Q (hA k ka) h (adj t)
    have eq := fixed_off_class Q (fix t) nK
    by_contra h
    have e := un t _ a h
    change z t (opp Q.cs Set.univ (l t)) = 0 at e
    linarith [one t]
  have collisions : ¬ Function.Injective l := by
    intro inj
    have sub : Finset.univ.image l ⊆ fixedNeighbors Q k := by
      rintro j hj
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
      exact (mem_fixedNeighbors Q).mpr ⟨adj t,fl t⟩
    have le := (Finset.card_le_card sub).trans (fixed_class_degree Q hd hb black (hA k ka) fk)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at le
    norm_num at le
  unfold Function.Injective at collisions
  push_neg at collisions
  obtain ⟨s,t,eq,st⟩ := collisions
  exact shared_contact_impossible Q hd hb black hA ka fk (fl s) (adj s) (pos s) (pos t)
    (fix s) (fix t) (zero s) (zero t) (one s) (eq ▸ one t) (neg s) (neg t) (orth s t st)

end HXDSGNAux

theorem DSGN.unitProof_DSGN : DSGN.UNIT_DSGN := by
  classical
  intro hd Q F b hb A hA y z hy hz neg orth fy fz cy cz xor
  constructor
  · rintro ⟨k,ka,rfl⟩
    apply HXDSGNAux.simple_sign Q hd hb hA ka (HXDSGNAux.tau_fixed_simple Q ka fy) hz neg orth fz
    intro t i ia
    apply cz t i ia
    exact fun h => (xor t).mp ⟨k,ka,rfl⟩ ⟨i,ia,h⟩
  · intro white
    by_contra h
    exact white (HXDSGNAux.nonsimple_sign Q hd hb hA hy neg orth fz cy xor h)

namespace HXDMDFAux

open F1 F16 F18 HXRF RSIDE DIMC

open HXRF.LD3AAux.U09b2Aux (group_mul colour_cross colour_act colour_invol prod_inv)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable section

private theorem unact (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) :
    grp Q g⁻¹ (grp Q g x) = x := by
  simpa only [inv_inv] using grp_inv_apply Q g⁻¹ x

private theorem act_inj (Q : CoxFactor) (g : Q.G) : Function.Injective (grp Q g) := by
  intro x y h
  simpa only [unact] using congrArg (grp Q g⁻¹) h

private theorem iso (Q : CoxFactor) (g : Q.G) (x y : Q.B →₀ ℝ) :
    bf Q (grp Q g x) (grp Q g y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

private theorem colourJ (Q : CoxFactor) (F : Refl) (k : Q.B) :
    InJ Q F k ↔ Q.chi.colour k = HXU06.jcol F := by cases F <;> rfl

private def lastColour (Q : CoxFactor) (F : Refl) : Bool :=
  if mid Q % 2 = 1 then !(HXU06.jcol F) else HXU06.jcol F

private theorem last_class (Q : CoxFactor) (F : Refl)
    (hp : OppTriv Q ↔ mid Q % 2 = 1) (k : Q.B) :
    DSGN.K0 Q F k ↔ Q.chi.colour k = lastColour Q F := by
  simp only [DSGN.K0, hp, colourJ, lastColour]
  by_cases h : mid Q % 2 = 1 <;> simp [h]
  cases Q.chi.colour k <;> cases HXU06.jcol F <;> decide

private theorem alt_last (Q : CoxFactor) (e : Bool) (n : ℕ) :
    alt Q e (n+1) = alt Q e n * Q.chi.prod (if n%2=0 then e else !e) := by
  induction n generalizing e with
  | zero => simp [alt]
  | succ n ih =>
    change Q.chi.prod e * alt Q (!e) (n+1) = (Q.chi.prod e * alt Q (!e) n) * _
    rw [ih, mul_assoc]
    by_cases h : n%2=0
    · have h' : (n+1)%2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n+1)%2 = 0 := by omega
      simp [h, h']

private theorem middle_words (sl : SLC.UNIT_SLC) (Q : CoxFactor) (F : Refl)
    (he : Q.chi.order % 2 = 0) :
    xw Q F (mid Q) = xw Q F (Q.chi.order-1-mid Q) * Q.chi.prod (lastColour Q F) ∧
    DIMC.cJ Q F * xw Q F (mid Q) =
      xw Q F (mid Q) * Q.chi.prod (lastColour Q F) * longest Q.cs Set.univ := by
  have hpos : 0 < Q.chi.order := orderOf_pos _
  obtain ⟨n, hn⟩ : ∃ n, mid Q = n+1 := by
    exact ⟨mid Q-1, by unfold mid; omega⟩
  have hprev : Q.chi.order - 1 - mid Q = n := by unfold mid at *; omega
  have step : xw Q F (mid Q) = xw Q F n * Q.chi.prod (lastColour Q F) := by
    unfold xw lastColour
    rw [hn, alt_last]
    by_cases h : n%2=0
    · have h' : (n+1)%2=1 := by omega
      simp [h,h']
    · have h' : (n+1)%2≠1 := by omega
      simp [h,h']
  refine ⟨by simpa only [hprev] using step, ?_⟩
  have u := (sl.2.2.1 Q F).1 (mid Q+1) (by unfold mid; omega)
  change DIMC.cJ Q F * xw Q F (mid Q) * longest Q.cs Set.univ = _ at u
  rw [show Q.chi.order-(mid Q+1) = n by omega] at u
  calc
    _ = xw Q F n * longest Q.cs Set.univ := by
      rw [← u, mul_assoc, U01Aux.longest_mul_self16, mul_one]
    _ = _ := by rw [step, mul_assoc (xw Q F n), colour_invol, mul_one]

private theorem alt_form (dc : DEFM.DEFM_C) (Q : CoxFactor) (F : Refl)
    (e : Bool) (n : ℕ) (x y : Q.B →₀ ℝ) :
    EF Q F (grp Q (alt Q e n) x) (grp Q (alt Q e n) y) =
      if n % 2 = 1 then EF Q F y x else EF Q F x y := by
  induction n generalizing e x y with
  | zero => simp [alt, grp]
  | succ n ih =>
    simp only [alt, group_mul, dc Q F, ih]
    by_cases h : n%2=1
    · have h' : (n+1)%2≠1 := by omega
      simp [h,h']
    · have h' : (n+1)%2=1 := by omega
      simp [h,h']

private def middleNodes (Q : CoxFactor) (F : Refl) (q : Q.B →₀ ℝ) : Set Q.B :=
  {k | DSGN.K0 Q F k ∧ grp Q (xw Q F (mid Q)) (simpleRoot k) ∈ MidA Q F q}

private theorem middle_mem (dm : DMID.DMID_A) (Q : CoxFactor) (F : Refl)
    (q : Q.B →₀ ℝ) (hq : FRC.QJ0 Q F q)
    (hp : OppTriv Q ↔ mid Q % 2 = 1)
    (hw : xw Q F (mid Q) = xw Q F (Q.chi.order-1-mid Q) * Q.chi.prod (lastColour Q F))
    (a : Q.B →₀ ℝ) :
    a ∈ MidA Q F q ↔ ∃ k ∈ middleNodes Q F q, grp Q (xw Q F (mid Q))⁻¹ a = simpleRoot k := by
  let w := xw Q F (mid Q)
  let p := xw Q F (Q.chi.order-1-mid Q)
  let d := lastColour Q F
  let v := grp Q w⁻¹ a
  have back : grp Q w v = a := grp_inv_apply Q w a
  constructor
  · intro ha
    have had := (dm Q F q hq).1 ha
    have hv : IsPosRoot Q v := had.1.2
    have neg : ¬ ∀ i, 0 ≤ grp Q (Q.chi.prod d) v i := by
      intro h
      apply ha.2.2
      refine ⟨ha.2.1.1, F16.Glue.geometricRepresentation_mem_roots Q.cs _ ha.1.1, ?_⟩
      have eq : grp Q p⁻¹ a = grp Q (Q.chi.prod d) v := by
        calc
          _ = grp Q p⁻¹ (grp Q w v) := congrArg (grp Q p⁻¹) back.symm
          _ = _ := by change grp Q p⁻¹ (grp Q (xw Q F (mid Q)) v) = _; rw [hw, group_mul, unact]
      intro i
      change grp Q p⁻¹ (-a) i ≤ 0
      simpa only [map_neg, eq, Finsupp.neg_apply, neg_nonpos] using (show 0 ≤ grp Q (Q.chi.prod d) v i from h i)
    obtain ⟨k, hk, ek⟩ := colour_cross Q d v hv neg
    refine ⟨k, ⟨(last_class Q F hp k).2 hk, ?_⟩, ek⟩
    change grp Q w (simpleRoot k) ∈ MidA Q F q
    rw [← ek, back]
    exact ha
  · rintro ⟨k,hk,ek⟩
    have e : a = grp Q w (simpleRoot k) := back.symm.trans (congrArg (grp Q w) ek)
    rw [e]
    exact hk.2

private theorem sum_image_nodes (Q : CoxFactor) {V : Type*} [AddCommMonoid V]
    (S : Set Q.B) (f : Q.B → (Q.B →₀ ℝ)) (hf : Function.Injective f)
    (v : (Q.B →₀ ℝ) → V) :
    (∑ᶠ a ∈ f '' S, v a) = ∑ i ∈ S.toFinite.toFinset, v (f i) := by
  classical
  have eq : f '' S = (↑(S.toFinite.toFinset.image f) : Set (Q.B →₀ ℝ)) := by ext; simp
  rw [eq, finsum_mem_coe_finset, Finset.sum_image (fun _ _ _ _ h => hf h)]

private theorem transport_sA (Q : CoxFactor) (g : Q.G) (S : Set Q.B) (v : Q.B →₀ ℝ) :
    sA Q ((fun k => grp Q g (simpleRoot k)) '' S) (grp Q g v) =
      grp Q g (sA Q (simpleRoot '' S) v) := by
  classical
  have hs := U07Aux.simple_injective Q
  unfold sA
  rw [sum_image_nodes Q S (fun k => grp Q g (simpleRoot k)) ((act_inj Q g).comp hs)
    (fun a => (2 * bf Q a (grp Q g v)) • a), sum_image_nodes Q S simpleRoot hs]
  simp only [iso, map_sub, map_sum, map_smul]

open Classical in
private theorem sA_coord (Q : CoxFactor) (S : Set Q.B) (v : Q.B →₀ ℝ) (k : Q.B) :
    (sA Q (simpleRoot '' S) v) k =
      v k - (if k ∈ S then 2 * bf Q (simpleRoot k) v else 0) := by
  classical
  rw [sA, sum_image_nodes Q S _ (U07Aux.simple_injective Q)]
  simp [simpleRoot, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem complement_action (Q : CoxFactor) (d : Bool) (S : Set Q.B)
    (hs : ∀ k ∈ S, Q.chi.colour k = d) (v : Q.B →₀ ℝ) :
    sA Q (simpleRoot '' S) (grp Q (Q.chi.prod d) v) =
      sA Q (simpleRoot '' {k | Q.chi.colour k = d ∧ k ∉ S}) v := by
  classical
  have undo : grp Q (Q.chi.prod d) (grp Q (Q.chi.prod d) v) = v := by
    simpa only [prod_inv] using grp_inv_apply Q (Q.chi.prod d) v
  ext k
  rw [sA_coord, sA_coord, colour_act]
  by_cases h : k ∈ S
  · have hc := hs k h
    have e := iso Q (Q.chi.prod d) (simpleRoot k) (grp Q (Q.chi.prod d) v)
    rw [U01Aux.grp_prod_simpleRoot_same_colour Q d hc, undo] at e
    have neg : -bf Q (simpleRoot k) v = bf Q (simpleRoot k) (grp Q (Q.chi.prod d) v) := by
      simpa [bf] using e
    have com : bf Q v (simpleRoot k) = bf Q (simpleRoot k) v := F16.Glue.geometricForm_comm _ _
    simp [hc,h,← neg,com]
  · by_cases hc : Q.chi.colour k = d <;>
      simp [h,hc,bf,F16.Glue.geometricForm_comm v (simpleRoot k)]

private theorem middle_star (Q : CoxFactor) (F : Refl) (q : Q.B →₀ ℝ)
    (hp : OppTriv Q ↔ mid Q % 2 = 1)
    (hw : DIMC.cJ Q F * xw Q F (mid Q) =
      xw Q F (mid Q) * Q.chi.prod (lastColour Q F) * longest Q.cs Set.univ)
    (hm : ∀ a, a ∈ MidA Q F q ↔
      ∃ k ∈ middleNodes Q F q, grp Q (xw Q F (mid Q))⁻¹ a = simpleRoot k)
    (v : Q.B →₀ ℝ) (hv : sig Q F q v = v) :
    DSGN.tau Q F (middleNodes Q F q) (grp Q (xw Q F (mid Q))⁻¹ v) =
      grp Q (xw Q F (mid Q))⁻¹ v := by
  classical
  let w := xw Q F (mid Q)
  let S := middleNodes Q F q
  let d := lastColour Q F
  let x := grp Q w⁻¹ v
  let o := Finsupp.mapDomain (opp Q.cs Set.univ) x
  have back : grp Q w x = v := grp_inv_apply Q w v
  have seteq : MidA Q F q = (fun k => grp Q w (simpleRoot k)) '' S := by
    ext a
    rw [hm a]
    constructor
    · rintro ⟨k,hk,e⟩
      exact ⟨k,hk,(congrArg (grp Q w) e).symm.trans (grp_inv_apply Q w a)⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k,hk,unact Q w _⟩
  have ho : grp Q (longest Q.cs Set.univ) x = -o :=
    U04Aux.Extreme.HalfTurn.opposition_linear Q (U01Aux.oppPerm Q) (fun _ => rfl) x
  have signEq : grp Q (DIMC.cJ Q F) v = grp Q w (grp Q (Q.chi.prod d) (-o)) := by
    rw [← back, ← group_mul, hw, group_mul, group_mul, ho]
  have co : {k | Q.chi.colour k = d ∧ k ∉ S} = {k | DSGN.K0 Q F k ∧ k ∉ S} := by
    ext k; simp only [Set.mem_ofPred_eq, last_class Q F hp, d]
  have hc := complement_action Q d S (fun k hk => (last_class Q F hp k).1 hk.1) (-o)
  rw [co] at hc
  change -(sA Q (MidA Q F q) (grp Q (DIMC.cJ Q F) v)) = v at hv
  rw [signEq, seteq, transport_sA, hc, ← map_neg] at hv
  have e := (act_inj Q w) (hv.trans back.symm)
  change sA Q (simpleRoot '' {k | DSGN.K0 Q F k ∧ k ∉ S}) o = x
  rw [← e]
  ext k
  by_cases h : DSGN.K0 Q F k ∧ k ∉ S <;> simp [sA_coord,Finsupp.neg_apply,bf,h]
  ring

private theorem middle_zero (de : DEFM.UNIT_DEFM) (Q : CoxFactor) (F : Refl)
    (q : Q.B →₀ ℝ) (hp : OppTriv Q ↔ mid Q % 2 = 1)
    (v : Q.B →₀ ℝ) (hz : ∀ a ∈ MidA Q F q, v ≠ a → EF Q F v a = 0)
    (k : Q.B) (hk : k ∈ middleNodes Q F q) (hn : grp Q (xw Q F (mid Q))⁻¹ v ≠ simpleRoot k) :
    (grp Q (xw Q F (mid Q))⁻¹ v) k = 0 := by
  let w := xw Q F (mid Q)
  let x := grp Q w⁻¹ v
  have back : grp Q w x = v := grp_inv_apply Q w v
  have ne : v ≠ grp Q w (simpleRoot k) := by
    intro e
    apply hn
    rw [e, unact]
  have h := hz _ hk.2 ne
  have form := alt_form de.2.2.1 Q F (!(HXU06.jcol F)) (mid Q) x (simpleRoot k)
  change EF Q F (grp Q w x) (grp Q w (simpleRoot k)) = _ at form
  rw [back, h] at form
  rcases hk.1 with ⟨t, c⟩ | ⟨t, c⟩
  · rw [ite_eq_left (hp.1 t), ((de.2.1 Q F k x).1 c).1] at form
    change x k = 0
    linarith
  · rw [ite_eq_right (fun e => t (hp.2 e)), ((de.2.1 Q F k x).2 c).1] at form
    change x k = 0
    linarith

private theorem branch_products (ds : DSYS.UNIT_DSYS) (dg : DGRM.DGRM_A)
    (Q : CoxFactor) (F : Refl) (b : Q.B) (hb : Br Q b)
    (q y : Q.B →₀ ℝ) (hy : y ∈ Dl Q F q) (z : Fin 3 → (Q.B →₀ ℝ))
    (hz : Function.Injective z) (hd : ∀ t, z t ∈ Dl Q F q)
    (hj : ∀ t, Jn Q y (z t)) :
    (∀ t, bf Q y (z t) < 0) ∧ (∀ s t, s ≠ t → bf Q (z s) (z t) = 0) := by
  classical
  have phi : RP Q {q} = RSD.PhiG Q q := by ext a; simp [RP, RSD.PhiG]
  obtain ⟨g,I,hg,_⟩ := ds.1 Q {q} (xw Q F (mid Q))
  rw [phi] at hg
  change Dl Q F q = _ at hg
  obtain ⟨i,_,iy⟩ := (Set.ext_iff.mp hg y).1 hy
  have inds (t) : ∃ k, grp Q g (simpleRoot k) = z t := by
    obtain ⟨k,_,hk⟩ := (Set.ext_iff.mp hg (z t)).1 (hd t)
    exact ⟨k,hk⟩
  choose k hk using inds
  have ij (t) : i ≠ k t := by
    intro e
    apply (hj t).1
    rw [← iy, e]
    exact hk t
  have pair (t) : bf Q (simpleRoot i) (simpleRoot (k t)) = bf Q y (z t) := by
    rw [← iy, ← hk, iso]
  have diff (t) : Q.chi.colour (k t) ≠ Q.chi.colour i := by
    intro he
    exact (hj t).2 ((pair t).symm.trans (U01Aux.form_simpleRoot_same_colour Q he.symm (ij t)))
  constructor
  · intro t
    have adj : (DGRM.Gr Q).Adj i (k t) :=
      ⟨ij t, Or.inl (fun h => (hj t).2 ((pair t).symm.trans h))⟩
    rw [← pair, ((dg Q).2.2.2 b hb).1 i (k t) adj]
    norm_num
  · intro s t hst
    have ne : k s ≠ k t := by
      intro e
      exact hst (hz ((hk s).symm.trans (e ▸ hk t)))
    have col : Q.chi.colour (k s) = Q.chi.colour (k t) := by
      have a := diff s
      have c := diff t
      revert a c
      cases Q.chi.colour (k s) <;> cases Q.chi.colour (k t) <;> cases Q.chi.colour i <;> decide
    rw [← hk s, ← hk t, iso]
    exact U01Aux.form_simpleRoot_same_colour Q col ne

theorem branch_sign : DMDF.UNIT_DMDF := by
  classical
  intro sl ds de dm dg dc sign Q F b hb q hq y hy z hiz hz jn fy fz zeros xorMem
  let w := xw Q F (mid Q)
  let S := middleNodes Q F q
  obtain ⟨he,hp⟩ := dc Q b hb
  obtain ⟨hw, hc⟩ := middle_words sl Q F he
  have mem := middle_mem dm Q F q hq hp hw
  have star := middle_star Q F q hp hc mem
  obtain ⟨p, o⟩ := branch_products ds dg Q F b hb q y hy z hiz hz jn
  apply (mem y).trans
  apply sign Q F b hb S (fun _ hk => hk.1) (grp Q w⁻¹ y) (fun t => grp Q w⁻¹ (z t))
  · exact hy.1.2
  · exact fun t => (hz t).1.2
  · exact fun t => (iso Q w⁻¹ y (z t)).trans_lt (p t)
  · exact fun s t h => (iso Q w⁻¹ (z s) (z t)).trans (o s t h)
  · exact star y fy
  · exact fun t => star (z t) (fz t)
  · exact middle_zero de Q F q hp y (fun a ha => (zeros a ha).1)
  · exact fun t => middle_zero de Q F q hp (z t) (fun a ha => (zeros a ha).2 t)
  · exact fun t => (mem y).symm.trans ((xorMem t).trans (not_congr (mem (z t))))

end

end HXDMDFAux

theorem DMDF.unitProof_DMDF : DMDF.UNIT_DMDF := by
  exact HXDMDFAux.branch_sign

namespace HXDCOLAux

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def arm (G : SimpleGraph V) (u v : V) : Finset V :=
  Finset.univ.filter (fun x => G.dist v x < G.dist u x)

@[simp] lemma mem_arm {u v x : V} :
    x ∈ arm G u v ↔ G.dist v x < G.dist u x := by
  simp [arm]

lemma arm_card (u v : V) :
    (arm G u v).card = {x | G.dist v x < G.dist u x}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  exact mem_arm

@[simp] lemma start_not_mem (u v : V) : u ∉ arm G u v := by simp

lemma end_mem {u v : V} (h : G.Adj u v) : v ∈ arm G u v := by
  simp [SimpleGraph.dist_eq_one_iff_adj.mpr h]

lemma step_length (T : G.IsTree) {u v x : V} (h : G.Adj u v) :
    G.dist u x = G.dist v x + 1 ∨ G.dist v x = G.dist u x + 1 := by
  have eu : G.dist u x = G.dist x u := SimpleGraph.dist_comm
  have ev : G.dist v x = G.dist x v := SimpleGraph.dist_comm
  rw [eu, ev]
  exact T.dist_eq_dist_add_one_of_adj x h

lemma step_unique (T : G.IsTree) {u v w x : V} (hv : G.Adj u v) (hw : G.Adj u w)
    (av : x ∈ arm G u v) (aw : x ∈ arm G u w) : v = w := by
  obtain ⟨p, hp⟩ := T.connected.exists_walk_length_eq_dist v x
  obtain ⟨q, hq⟩ := T.connected.exists_walk_length_eq_dist w x
  have lp : (p.cons hv).length = G.dist u x := by
    rw [Walk.length_cons, hp]
    have := step_length T (x := x) hv
    have := mem_arm.mp av
    omega
  have lq : (q.cons hw).length = G.dist u x := by
    rw [Walk.length_cons, hq]
    have := step_length T (x := x) hw
    have := mem_arm.mp aw
    omega
  have eq := (T.isAcyclic.subsingleton_path u x).elim
    ⟨p.cons hv, (p.cons hv).isPath_of_length_eq_dist lp⟩
    ⟨q.cons hw, (q.cons hw).isPath_of_length_eq_dist lq⟩
  have eq' := congrArg (fun a : G.Path u x => a.val.snd) eq
  simpa only [Walk.snd_cons] using eq'

lemma step_exists (T : G.IsTree) {u x : V} (hne : x ≠ u) :
    ∃ v, G.Adj u v ∧ x ∈ arm G u v := by
  obtain ⟨p, hp⟩ := T.connected.exists_walk_length_eq_dist u x
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    refine ⟨_, h, mem_arm.mpr ?_⟩
    rw [Walk.length_cons] at hp
    have := G.dist_le q
    omega

lemma arm_split (T : G.IsTree) {u v : V} (huv : G.Adj u v)
    (hd : (G.neighborSet v).ncard ≤ 2) :
    arm G u v = {v} ∨
      ∃ w, G.Adj v w ∧ w ≠ u ∧
        (∀ z, G.Adj v z → z ≠ u → z = w) ∧
        arm G u v = insert v (arm G v w) := by
  classical
  have desc (x : V) (hx : x ≠ v) :
      x ∈ arm G u v ↔ ∃ w, G.Adj v w ∧ w ≠ u ∧ x ∈ arm G v w := by
    constructor
    · intro ax
      obtain ⟨w, hw, aw⟩ := step_exists T hx
      refine ⟨w, hw, ?_, aw⟩
      rintro rfl
      exact (asymm (mem_arm.mp ax) (mem_arm.mp aw))
    · rintro ⟨w, hw, hne, aw⟩
      rcases step_length T (x := x) huv with h | h
      · exact mem_arm.mpr (by omega)
      · exact (hne (step_unique T hw huv.symm aw (mem_arm.mpr (by omega)))).elim
  by_cases ex : ∃ w, G.Adj v w ∧ w ≠ u
  · obtain ⟨w, hw, hne⟩ := ex
    have uniq : ∀ z, G.Adj v z → z ≠ u → z = w := by
      intro z hz hzu
      by_contra hzw
      have sub : ({u,w,z} : Finset V) ⊆ G.neighborFinset v := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr huv.symm
        · exact (G.mem_neighborFinset _ _).mpr hw
        · exact (G.mem_neighborFinset _ _).mpr hz
      have hc := Finset.card_le_card sub
      have h3 : ({u,w,z} : Finset V).card = 3 := by
        simp [hne.symm, hzu.symm, Ne.symm hzw]
      rw [h3, G.card_neighborFinset_eq_degree] at hc
      rw [G.ncard_neighborSet] at hd
      omega
    refine Or.inr ⟨w, hw, hne, uniq, ?_⟩
    ext x
    by_cases h : x = v
    · subst x
      simp [end_mem huv]
    · rw [desc x h, Finset.mem_insert, or_iff_right h]
      exact ⟨fun ⟨z,hz,hzu,az⟩ => uniq z hz hzu ▸ az, fun aw => ⟨w,hw,hne,aw⟩⟩
  · left
    ext x
    by_cases h : x = v
    · subst x
      simp [end_mem huv]
    · simp only [Finset.mem_singleton]
      rw [desc x h]
      exact ⟨fun ⟨w,hw,hn,_⟩ => (ex ⟨w,hw,hn⟩).elim, fun eq => (h eq).elim⟩

lemma arm_count (T : G.IsTree) (K : G ≃g G) (s : V → ℤ)
    (alt : ∀ a b, K a = a → K b = b → G.Adj a b → s a = -s b)
    (u v : V) (huv : G.Adj u v) (fu : K u = u) (fv : K v = v)
    (bd : ∀ x ∈ arm G u v, (G.neighborSet x).ncard ≤ 2) :
    (∀ x ∈ arm G u v, K x = x) ∧
    ∑ x ∈ arm G u v, s x = (if Odd (arm G u v).card then s v else 0) := by
  classical
  rcases arm_split T huv (bd v (end_mem huv)) with h | ⟨w, hw, hne, uniq, h⟩
  · rw [h]
    simpa using fv
  · have fw : K w = w := uniq _ (by simpa only [fv] using K.map_rel_iff.mpr hw)
        (fun he => hne (K.injective (he.trans fu.symm)))
    have small : ∀ x ∈ arm G v w, (G.neighborSet x).ncard ≤ 2 := by
      intro x hx
      exact bd x (h ▸ Finset.mem_insert_of_mem hx)
    have ltcard : (arm G v w).card < (arm G u v).card := by
      rw [h, Finset.card_insert_of_notMem (start_not_mem v w)]
      omega
    obtain ⟨fixed, total⟩ := arm_count T K s alt v w hw fv fw small
    rw [h, Finset.card_insert_of_notMem (start_not_mem v w),
      Finset.sum_insert (start_not_mem v w), total]
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact fv
      · exact fixed x hx
    · have sw := alt v w fv fw hw
      split_ifs <;> simp_all [Nat.odd_iff]
      all_goals omega
termination_by (arm G u v).card

noncomputable def neighbors (G : SimpleGraph V) (b : V) : Finset V := by
  classical exact (G.neighborSet b).toFinset

@[simp] lemma mem_neighbors {b c : V} : c ∈ neighbors G b ↔ G.Adj b c := by
  classical exact Set.mem_toFinset

lemma neighbors_card (b : V) : (neighbors G b).card = (G.neighborSet b).ncard := by
  classical exact (Set.ncard_eq_toFinset_card' _).symm

lemma sum_arms (T : G.IsTree) (f : V → ℤ) (b : V) :
    ∑ x, f x = f b + ∑ c ∈ neighbors G b, ∑ x ∈ arm G b c, f x := by
  classical
  have one (x : V) : (∑ c ∈ neighbors G b, if G.dist c x < G.dist b x then f x else 0) =
      if x = b then 0 else f x := by
    by_cases hx : x = b
    · subst x
      simp
    · obtain ⟨c, hc, ac⟩ := step_exists T hx
      rw [ite_eq_right hx, Finset.sum_eq_single c, ite_eq_left (mem_arm.mp ac)]
      · intro d hd hdc
        apply ite_eq_right
        intro ad
        exact hdc (step_unique T (mem_neighbors.mp hd) hc (mem_arm.mpr ad) ac)
      · exact fun hn => (hn (mem_neighbors.mpr hc)).elim
  simp_rw [arm, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [one]
  calc
    ∑ x, f x = ∑ x, ((if x = b then f b else 0) + (if x = b then 0 else f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs with h <;> simp_all
    _ = _ := by rw [Finset.sum_add_distrib]; simp

noncomputable def active (G : SimpleGraph V) (K : G ≃g G) (b : V) : Finset V := by
  classical exact (neighbors G b).filter (fun c => K c = c ∧ Odd (arm G b c).card)

@[simp] lemma mem_active (K : G ≃g G) {b c : V} :
    c ∈ active G K b ↔ G.Adj b c ∧ K c = c ∧ Odd (arm G b c).card := by
  classical simp [active]

lemma active_sub (K : G ≃g G) (b : V) : active G K b ⊆ neighbors G b :=
  fun _ h => mem_neighbors.mpr ((mem_active K).mp h).1

lemma fixed_of_full (T : G.IsTree) (K : G ≃g G) (s : V → ℤ)
    (alt : ∀ a b, K a = a → K b = b → G.Adj a b → s a = -s b)
    (b : V) (fb : K b = b) (away : ∀ x, x ≠ b → (G.neighborSet x).ncard ≤ 2)
    (full : active G K b = neighbors G b) : ∀ x, K x = x := by
  intro x
  by_cases h : x = b
  · simpa only [h] using fb
  obtain ⟨c, hc, ac⟩ := step_exists T h
  have fc := ((mem_active K).mp (full ▸ mem_neighbors.mpr hc)).2.1
  have small (y) (hy : y ∈ arm G b c) := away y (fun e => start_not_mem b c (e ▸ hy))
  exact (arm_count T K s alt b c hc fb fc small).1 x ac

lemma root_formula (T : G.IsTree) (K : G ≃g G) (s : V → ℤ)
    (alt : ∀ a b, K a = a → K b = b → G.Adj a b → s a = -s b)
    (b : V) (fb : K b = b) (away : ∀ x, x ≠ b → (G.neighborSet x).ncard ≤ 2) :
    ∑ x ∈ Finset.univ.filter (fun x => K x = x), s x =
      s b + (active G K b).card * (-s b) := by
  classical
  let f (x : V) : ℤ := if K x = x then s x else 0
  have branch (c) (hc : c ∈ neighbors G b) :
      ∑ x ∈ arm G b c, f x = if K c = c ∧ Odd (arm G b c).card then -s b else 0 := by
    have bc := mem_neighbors.mp hc
    by_cases fc : K c = c
    · have small (y) (hy : y ∈ arm G b c) := away y (fun e => start_not_mem b c (e ▸ hy))
      obtain ⟨fx, val⟩ := arm_count T K s alt b c bc fb fc small
      have eq : ∑ x ∈ arm G b c, f x = ∑ x ∈ arm G b c, s x :=
        Finset.sum_congr rfl (fun x hx => ite_eq_left (fx x hx))
      rw [eq, val]
      simp [fc, alt c b fc fb bc.symm]
    · rw [ite_eq_right (fun h => fc h.1)]
      apply Finset.sum_eq_zero
      intro x hx
      apply ite_eq_right
      intro fx
      have kc : G.Adj b (K c) := by simpa only [fb] using K.map_rel_iff.mpr bc
      have ax : x ∈ arm G b (K c) := by
        apply mem_arm.mpr
        have h₁ := K.dist_eq c x
        rw [fx] at h₁
        rw [h₁]
        exact mem_arm.mp hx
      exact fc (step_unique T kc bc ax hx)
  rw [Finset.sum_filter]
  change (∑ x, f x) = _
  rw [sum_arms T f b]
  have hf : f b = s b := ite_eq_left fb
  rw [hf, Finset.sum_congr rfl branch]
  congr 1
  rw [← Finset.sum_filter]
  simp [active]

lemma even_fixed_sum (κ : Equiv.Perm V) (inv : ∀ x, κ (κ x) = x)
    (ev : Even (Fintype.card V)) (s : V → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    Even (∑ x ∈ Finset.univ.filter (fun x => κ x = x), s x) := by
  classical
  have pow : κ ^ 2 ^ 1 = 1 := by
    simp only [pow_one, pow_two]
    exact Equiv.ext inv
  have par := Equiv.Perm.card_compl_support_modEq (p := 2) (n := 1) pow
  have eq : κ.supportᶜ = Finset.univ.filter (fun x => κ x = x) := by
    ext x
    simp [Equiv.Perm.mem_support]
  rw [eq] at par
  change _ % 2 = _ % 2 at par
  have aux (a : Finset V) : (∑ x ∈ a, s x) % 2 = (a.card : ℤ) % 2 := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert x a hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      rcases hs x with h | h <;> rw [h] <;> omega
  have hp := aux (Finset.univ.filter (fun x => κ x = x))
  rcases ev with ⟨k,hk⟩
  exact ⟨(∑ x ∈ Finset.univ.filter (fun x => κ x = x), s x) / 2, by omega⟩

end HXDCOLAux

open SimpleGraph

theorem DCOL.unitProof_DCOL : DCOL.UNIT_DCOL := by
  classical
  intro V _ _ G T deg uniq κ aut inv ev s hs alt
  let K : G ≃g G := { toEquiv := κ, map_rel_iff' := aut _ _ }
  have away3 (b) (hb : (G.neighborSet b).ncard = 3) :
      ∀ x, x ≠ b → (G.neighborSet x).ncard ≤ 2 := by
    intro x h
    have d := deg x
    have ne : (G.neighborSet x).ncard ≠ 3 := fun hx => h (uniq x b hx hb)
    omega
  constructor
  · intro b hb arms id
    have fix (x : V) : K x = x := by change κ x = x; rw [id]; rfl
    have eq : HXDCOLAux.active G K b = HXDCOLAux.neighbors G b := by
      ext c
      rw [HXDCOLAux.mem_active, HXDCOLAux.mem_neighbors]
      exact ⟨And.left, fun hc => ⟨hc, fix c, HXDCOLAux.arm_card b c ▸ arms c hc⟩⟩
    have f := HXDCOLAux.root_formula T K s alt b (fix b) (away3 b hb)
    rw [eq, HXDCOLAux.neighbors_card, hb] at f
    calc
      ∑ v, s v = s b + (3 : ℤ) * (-s b) := by simpa [fix] using f
      _ = -2 * s b := by ring
  · intro hn
    by_cases existsFixed : ∃ x, κ x = x
    · obtain ⟨a, fa⟩ := existsFixed
      have root : ∃ b, K b = b ∧ ∀ x, x ≠ b → (G.neighborSet x).ncard ≤ 2 := by
        by_cases br : ∃ b, (G.neighborSet b).ncard = 3
        · obtain ⟨b,hb⟩ := br
          have db : (G.neighborSet (K b)).ncard = 3 := by
            rw [← K.image_neighborSet, Set.ncard_image_of_injective _ K.injective, hb]
          exact ⟨b, uniq (K b) b db hb, away3 b hb⟩
        · refine ⟨a, fa, fun x _ => ?_⟩
          have h := deg x
          have h' : (G.neighborSet x).ncard ≠ 3 := fun ex => br ⟨x,ex⟩
          omega
      obtain ⟨b,fb,away⟩ := root
      have f := HXDCOLAux.root_formula T K s alt b fb away
      change (∑ x ∈ Finset.univ.filter (fun x => κ x = x), s x) = _ at f
      have le := Finset.card_le_card (HXDCOLAux.active_sub K b)
      have dc := HXDCOLAux.neighbors_card (G := G) b
      have db := deg b
      have ne : (HXDCOLAux.active G K b).card ≠ 3 := by
        intro eq
        have full := Finset.eq_of_subset_of_card_le (HXDCOLAux.active_sub K b) (by omega)
        have fixed := HXDCOLAux.fixed_of_full T K s alt b fb away full
        apply hn
        refine ⟨b, by omega, ?_, Equiv.ext fixed⟩
        intro c hc
        have mem : c ∈ HXDCOLAux.active G K b := full ▸ HXDCOLAux.mem_neighbors.mpr hc
        rw [← HXDCOLAux.arm_card]
        exact ((HXDCOLAux.mem_active K).mp mem).2.2
      have even := HXDCOLAux.even_fixed_sum κ inv ev s hs
      rw [f] at even ⊢
      obtain ⟨k,hk⟩ := even
      rcases hs b with hb | hb <;> rw [hb] at hk ⊢ <;> push_cast at * <;> omega
    · have e : Finset.univ.filter (fun x => κ x = x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact existsFixed ⟨x, (Finset.mem_filter.mp hx).2⟩
      rw [e, Finset.sum_empty]

namespace HXDZSMAux

open F1 F16 F18 HXRF RSIDE DIMC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

abbrev Vec (Q : CoxFactor) := Q.B →₀ ℝ

variable {Q : CoxFactor}

theorem star_maps_zero {F : Refl} {q d : Vec Q} {Z : Set (Vec Q)}
    (hZ : Z = {a | a ∈ Dl Q F q ∧ bf Q a d = 0})
    (hi : Function.Involutive (sig Q F q))
    (hm : Set.MapsTo (sig Q F q) (Dl Q F q) (Dl Q F q))
    (hf : ∀ a ∈ Dl Q F q, bf Q a d ≠ 0 → sig Q F q a = a) :
    Set.MapsTo (sig Q F q) Z Z := by
  subst Z
  intro a ha
  refine ⟨hm ha.1, ?_⟩
  by_contra hn
  have e := hf _ (hm ha.1) hn
  rw [hi a] at e
  exact hn (e ▸ ha.2)

theorem simple_family_independent (g : Q.G) :
    LinearIndependent ℝ (fun i : Q.B => grp Q g (simpleRoot i)) := by
  have h : LinearIndependent ℝ (simpleRoot : Q.B → Vec Q) :=
    Finsupp.linearIndependent_single_one (ι := Q.B) (R := ℝ)
  apply h.map' (grp Q g)
  apply LinearMap.ker_eq_bot.mpr
  exact U09pAux.grp_inj Q g

theorem subsystem_independent (ds : DSYS.DSYS_A) (X : Set (Vec Q)) (y : Q.G) :
    LinearIndepOn ℝ id (Smp Q (PS Q y (RP Q X))) := by
  obtain ⟨g, I, he, _⟩ := ds Q X y
  rw [he]
  exact ((simple_family_independent (Q := Q) g).linearIndepOn (↑I : Set Q.B)).id_image

theorem subsystem_finite (ds : DSYS.DSYS_A) (X : Set (Vec Q)) (y : Q.G) :
    (Smp Q (PS Q y (RP Q X))).Finite := by
  obtain ⟨g, I, he, _⟩ := ds Q X y
  rw [he]
  exact I.finite_toSet.image _

theorem span_eigen_zero (ds : DSYS.DSYS_D) (w y : Q.G) {Z C : Set (Vec Q)}
    (hZ : Z = Smp Q (PS Q y (RP Q {x | grp Q w x = x ∨ grp Q w x = -x})))
    (hC : C ⊆ Z) {x : Vec Q} (hx : x ∈ Submodule.span ℝ C)
    (he : grp Q w x = x ∨ grp Q w x = -x) : x = 0 := by
  subst Z
  apply (ds Q {v | grp Q w v = v ∨ grp Q w v = -v} y).2 x
  · exact Submodule.span_mono (fun c hc => (hC hc).1.1) hx
  · exact fun a ha => ha.1.1.2 x he

theorem even_of_no_real_eigenvector {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (m : Module.End ℝ V)
    (h : ∀ (t : ℝ) (v : V), m v = t • v → v = 0) : Even (Module.finrank ℝ V) := by
  by_contra hn
  have ho : Odd m.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Nat.not_even_iff_odd.mp hn
  obtain ⟨t, ht⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly m t).2 ht).exists_hasEigenvector
  exact hv.2 (h t v (Module.End.mem_eigenspace_iff.mp hv.1))

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
theorem even_stable_component (ds : DSYS.UNIT_DSYS) (w y : Q.G) {Z C : Set (Vec Q)}
    (hZ : Z = Smp Q (PS Q y (RP Q {x | grp Q w x = x ∨ grp Q w x = -x})))
    (hC : C ⊆ Z)
    (hp : ∀ x ∈ Submodule.span ℝ C, grp Q w x ∈ Submodule.span ℝ C) : Even C.ncard := by
  classical
  have hli : LinearIndepOn ℝ id C := (subsystem_independent ds.1 _ y).mono (hZ ▸ hC)
  rw [← finrank_span_set_eq_ncard hli]
  let E := Submodule.span ℝ C
  let m : Module.End ℝ E := (grp Q w).restrict hp
  refine even_of_no_real_eigenvector (V := ↥E) m (fun t x hex => ?_)
  by_contra hx
  have he : grp Q w (x : Vec Q) = t • (x : Vec Q) :=
    congrArg Subtype.val hex
  have hn : (x : Vec Q) ≠ 0 := fun e => hx (Subtype.ext e)
  have hi := F16.Glue.geometricForm_geometricRepresentation Q.cs w x.val x.val
  change bf Q (grp Q w x.val) (grp Q w x.val) = bf Q x.val x.val at hi
  rw [he] at hi
  simp only [bf, map_smul, LinearMap.smul_apply, smul_eq_mul] at hi
  have hpos := F8.geometricForm_pos Q.cs x.val hn
  have hz : (t*t-1) * bf Q x.val x.val = 0 := by unfold bf; linarith only [hi]
  have ht2 := (mul_eq_zero.mp hz).resolve_right hpos.ne'
  have hor : t = 1 ∨ t = -1 := by
    have hprod : (t-1)*(t+1) = 0 := by nlinarith only [ht2]
    rcases mul_eq_zero.mp hprod with h' | h'
    · left; linarith
    · right; linarith
  apply hn (span_eigen_zero ds.2.2.2.1 w y hZ hC x.property ?_)
  rcases hor with rfl | rfl
  · exact Or.inl (by simpa using he)
  · exact Or.inr (by simpa using he)

/-- A local group element fixes the orthogonal complement pointwise. -/
def LocalAt (Q : CoxFactor) (C : Set (Vec Q)) (v : Q.G) : Prop :=
  ∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x

theorem local_one (C : Set (Vec Q)) : LocalAt Q C 1 :=
  fun x _ => U09b3Aux.one_apply Q x

theorem local_mul {C : Set (Vec Q)} {u v : Q.G}
    (hu : LocalAt Q C u) (hv : LocalAt Q C v) : LocalAt Q C (u*v) := by
  intro x hx
  rw [U01Aux.grp_mul, hv x hx, hu x hx]

theorem local_inv {C : Set (Vec Q)} {u : Q.G} (hu : LocalAt Q C u) : LocalAt Q C u⁻¹ := by
  intro x hx
  conv_lhs => arg 2; rw [← hu x hx]
  exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs u x

theorem span_pair_zero {C : Set (Vec Q)} {a : Vec Q} (ha : ∀ c ∈ C, bf Q a c = 0)
    {x : Vec Q} (hx : x ∈ Submodule.span ℝ C) : bf Q a x = 0 := by
  have h : Submodule.span ℝ C ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M a) :=
    Submodule.span_le.mpr (fun _ hc => ha _ hc)
  exact h hx

theorem ortho_outside {Z C : Set (Vec Q)} (hc : IsCompS Q Z C)
    {r : Vec Q} (hr : r ∈ Z) (hn : r ∉ C) : ∀ c ∈ C, bf Q c r = 0 := by
  intro c h
  by_contra hne
  exact hn (hc.2.2.1 c h r hr ⟨fun e => hn (e ▸ h), hne⟩)

theorem conjugate_reflection (g : Q.G) (i : Q.B) (x : Vec Q) :
    grp Q (g * Q.cs.simple i * g⁻¹) x =
      x - (2 * bf Q (grp Q g (simpleRoot i)) x) • grp Q g (simpleRoot i) := by
  have hpair : bf Q (simpleRoot i) (grp Q g⁻¹ x) = bf Q (grp Q g (simpleRoot i)) x := by
    conv_rhs => arg 3; rw [← grp_inv_apply Q g x]
    exact (F16.Glue.geometricForm_geometricRepresentation Q.cs g _ _).symm
  rw [U01Aux.grp_mul, U01Aux.grp_mul]
  change grp Q g (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) _) = _
  rw [F16.Glue.geometricRepresentation_simple_apply]
  change grp Q g (grp Q g⁻¹ x - (2 * bf Q (simpleRoot i) (grp Q g⁻¹ x)) • simpleRoot i) = _
  rw [map_sub, map_smul, grp_inv_apply, hpair]

theorem restrict_to_component (g : Q.G) (I : Finset Q.B) {Z C : Set (Vec Q)}
    (hZ : Z = (fun i => grp Q g (simpleRoot i)) '' (↑I : Set Q.B))
    (hc : IsCompS Q Z C) (z : Q.G) (hz : LocalAt Q Z z) :
    ∃ v : Q.G, LocalAt Q C v ∧ ∀ x ∈ Submodule.span ℝ C,
      grp Q z x = grp Q v x ∧ grp Q v x ∈ Submodule.span ℝ C := by
  classical
  have hfix := hz (grp Q g (eL Q I)) (by
    rw [hZ]
    rintro _ ⟨i, hi, rfl⟩
    calc
      _ = bf Q (simpleRoot i) (eL Q I) :=
        F16.Glue.geometricForm_geometricRepresentation Q.cs g _ _
      _ = bf Q (eL Q I) (simpleRoot i) := F16.Glue.geometricForm_comm _ _
      _ = 0 := by
        rw [eL_pair Q I (U09b2Aux.omega_exists Q)]
        exact ite_eq_left (show i ∈ I from hi))
  have hpar : g⁻¹ * z * g ∈ parabolic Q.cs (↑I : Set Q.B) := by
    apply (LD3BAux.el_stabilizer Q I _).mp
    rw [U01Aux.grp_mul, U01Aux.grp_mul, hfix]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g _
  obtain ⟨ω, hω, he⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).mp hpar
  have hz' : z = g * Q.cs.wordProd ω * g⁻¹ := by rw [he]; group
  rw [hz']
  clear he hz' hz hpar hfix z
  induction ω with
  | nil =>
    refine ⟨1, local_one C, fun x hx => ?_⟩
    simpa [U09b3Aux.one_apply, CoxeterSystem.wordProd_nil] using hx
  | cons i l ih =>
    obtain ⟨v, hv, hagree⟩ := ih fun j hj => hω j (List.mem_cons_of_mem _ hj)
    let r := grp Q g (simpleRoot i)
    let t := g * Q.cs.simple i * g⁻¹
    have hr : r ∈ Z := hZ ▸ ⟨i, hω i List.mem_cons_self, rfl⟩
    have hfactor : g * Q.cs.wordProd (i::l) * g⁻¹ = t * (g * Q.cs.wordProd l * g⁻¹) := by
      rw [CoxeterSystem.wordProd_cons]; dsimp [t]; group
    by_cases hrC : r ∈ C
    · have ht : LocalAt Q C t := by
        intro x hx
        rw [conjugate_reflection, show bf Q (grp Q g (simpleRoot i)) x = 0 from hx r hrC]
        simp
      refine ⟨t*v, local_mul ht hv, fun x hx => ?_⟩
      obtain ⟨he, hm⟩ := hagree x hx
      rw [hfactor, U01Aux.grp_mul Q t (g * Q.cs.wordProd l * g⁻¹),
        U01Aux.grp_mul Q t v, he]
      refine ⟨rfl, ?_⟩
      rw [show t = g * Q.cs.simple i * g⁻¹ from rfl, conjugate_reflection]
      exact (Submodule.span ℝ C).sub_mem hm ((Submodule.span ℝ C).smul_mem _ (Submodule.subset_span hrC))
    · refine ⟨v, hv, fun x hx => ?_⟩
      obtain ⟨he, hm⟩ := hagree x hx
      refine ⟨?_, hm⟩
      rw [hfactor, U01Aux.grp_mul, he, conjugate_reflection]
      have horth : bf Q r (grp Q v x) = 0 :=
        span_pair_zero (fun c h => (F16.Glue.geometricForm_comm _ _).trans (ortho_outside hc hr hrC c h)) hm
      change grp Q v x - (2 * bf Q r (grp Q v x)) • r = grp Q v x
      simp [horth]

theorem oddAt_iff_fixed (ds : DSYS.UNIT_DSYS) (dg : DGRM.DGRM_B)
    (F : Refl) (q : Vec Q) (w y : Q.G) (X : Set (Vec Q)) {Z C : Set (Vec Q)} {b : Vec Q}
    (hZ : Z = Smp Q (PS Q y (RP Q X))) (hs : Set.MapsTo (sig Q F q) Z Z)
    (hg : ∃ g : Q.G, ∀ x, sig Q F q x = -grp Q g x)
    (z : Q.G) (hz : LocalAt Q Z z) (hw : ∀ x, grp Q w x = -sig Q F q (grp Q z x))
    (ho : OddShape Q Z C b) :
    OddAt Q Z C w b ↔ ∀ c ∈ C, sig Q F q c = c := by
  classical
  obtain ⟨g,I,hI,_⟩ := ds.1 Q X y
  obtain ⟨m, hm, hneg⟩ := dg Q X y C b (hZ ▸ ho)
  have hZx (c) (hc : c ∈ Z) (x) (hx : x ∈ X) : bf Q c x = 0 := by
    rw [hZ] at hc
    exact hc.1.1.2 x hx
  constructor
  · rintro ⟨_, v, hv, he⟩
    obtain ⟨u, hu, hau⟩ := restrict_to_component g I (hZ.trans hI) ho.1 z⁻¹ (local_inv hz)
    let t := v * u * m
    have ht : LocalAt Q C t := local_mul (local_mul hv hu) hm
    have ht' (c) (hc : c ∈ C) : grp Q t c = sig Q F q c := by
      obtain ⟨eu, hmem⟩ := hau c (Submodule.subset_span hc)
      have hmap : Set.EqOn (grp Q w) (grp Q v) C := fun a ha => he a ha
      have e := hw (grp Q z⁻¹ c)
      rw [grp_inv_apply] at e
      change grp Q (v*u*m) c = _
      rw [U01Aux.grp_mul, hneg c hc, map_neg, U01Aux.grp_mul,
        ← LinearMap.eqOn_span hmap hmem, ← eu, e, neg_neg]
    have hid := (ds.2.2.2.2 Q X y t (fun x hx => ht x (fun c hc => hZx c (ho.1.1 hc) x hx))).2
    have hperm : ∀ a ∈ Z, grp Q t a ∈ Z := by
      intro a ha
      by_cases hc : a ∈ C
      · rw [ht' a hc]
        exact hs ha
      · rw [ht a (ortho_outside ho.1 ha hc)]
        exact ha
    rw [hZ] at hperm
    have e := hid hperm
    intro c hc
    rw [← ht' c hc, e, U09b3Aux.one_apply]
  · intro hall
    obtain ⟨u,hu,hau⟩ := restrict_to_component g I (hZ.trans hI) ho.1 z hz
    obtain ⟨k,hk⟩ := hg
    have hstar : Set.EqOn (-(grp Q k)) (LinearMap.id : Module.End ℝ (Vec Q)) C := by
      intro a ha
      change -grp Q k a = a
      rw [← hk, hall a ha]
    have hmspan : Set.EqOn (grp Q m) (-(LinearMap.id : Module.End ℝ (Vec Q))) C :=
      fun a ha => hneg a ha
    refine ⟨ho, m*u, local_mul hm hu, fun c hc => ?_⟩
    obtain ⟨eu, hmem⟩ := hau c (Submodule.subset_span hc)
    have e : sig Q F q (grp Q u c) = grp Q u c := (hk _).trans (LinearMap.eqOn_span hstar hmem)
    rw [hw, eu, e, U01Aux.grp_mul]
    exact (LinearMap.eqOn_span (f := grp Q m) (g := -(LinearMap.id : Module.End ℝ (Vec Q))) hmspan hmem).symm

theorem even_of_star_stable (ds : DSYS.UNIT_DSYS) (F : Refl) (q : Vec Q) (w y : Q.G)
    {Z C : Set (Vec Q)} (hc : IsCompS Q Z C)
    (hZ : Z = Smp Q (PS Q y (RP Q {x | grp Q w x = x ∨ grp Q w x = -x})))
    (hs : Set.MapsTo (sig Q F q) C C) (hg : ∃ g : Q.G, ∀ x, sig Q F q x = -grp Q g x)
    (z : Q.G) (hz : LocalAt Q Z z) (hw : ∀ x, grp Q w x = -sig Q F q (grp Q z x)) :
    Even C.ncard := by
  obtain ⟨g, I, hI, _⟩ := ds.1 Q {x | grp Q w x = x ∨ grp Q w x = -x} y
  obtain ⟨v, _, hag⟩ := restrict_to_component g I (hZ.trans hI) hc z hz
  obtain ⟨k, hk⟩ := hg
  let S := Submodule.span ℝ C
  have hp : S ≤ S.comap (grp Q k) := by
    apply Submodule.span_le.mpr
    intro c hc'
    change grp Q k c ∈ S
    have hmem := (Submodule.subset_span (R := ℝ) (hs hc'))
    rw [hk] at hmem
    exact S.neg_mem_iff.mp hmem
  apply even_stable_component ds w y hZ hc.1
  intro x hx
  obtain ⟨he, hm⟩ := hag x hx
  rw [hw, hk, neg_neg, he]
  exact hp hm

theorem jn_symm {a b : Vec Q} (h : Jn Q a b) : Jn Q b a :=
  ⟨h.1.symm, fun e => h.2 ((F16.Glue.geometricForm_comm _ _).trans e)⟩

def rootGraph (Q : CoxFactor) (S : Set (Vec Q)) : SimpleGraph S where
  Adj a b := Jn Q a.val b.val
  symm := ⟨fun _ _ h => jn_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reachable_closed {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (h : ∀ a b, P a → G.Adj a b → P b) {a b : V} (ha : P a) (hr : G.Reachable a b) : P b := by
  rw [G.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ha
  | tail _ e ih => exact h _ _ ih e

theorem component_connected {Z C : Set (Vec Q)} (hc : IsCompS Q Z C) : (rootGraph Q C).Connected := by
  let G := rootGraph Q C
  refine { preconnected := ?_, nonempty := hc.2.1.to_subtype }
  intro a b
  let D := {v : Vec Q | ∃ h : v ∈ C, G.Reachable a ⟨v,h⟩}
  have hD : D = C := hc.2.2.2 D (fun _ ⟨hv,_⟩ => hv)
    ⟨a, a.property, SimpleGraph.Reachable.rfl⟩ (by
      rintro x ⟨hx,hr⟩ y hy hxy
      exact ⟨hy, hr.trans (SimpleGraph.Adj.reachable (G := G) (u := ⟨x,hx⟩) (v := ⟨y,hy⟩) hxy)⟩)
  obtain ⟨_, hr⟩ := hD.ge b.property
  exact hr

theorem component_eq_of_inter {Z C D : Set (Vec Q)} (hC : IsCompS Q Z C)
    (hD : IsCompS Q Z D) {a : Vec Q} (hc : a ∈ C) (hd : a ∈ D) : C = D := by
  have eC := hC.2.2.2 (C ∩ D) Set.inter_subset_left ⟨a,hc,hd⟩
    (fun _ hx _ hy h => ⟨hy, hD.2.2.1 _ hx.2 _ (hC.1 hy) h⟩)
  have eD := hD.2.2.2 (C ∩ D) Set.inter_subset_right ⟨a,hc,hd⟩
    (fun _ hx _ hy h => ⟨hC.2.2.1 _ hx.1 _ (hD.1 hy) h,hy⟩)
  exact eC.symm.trans eD

def rootsOfComponent {Z : Set (Vec Q)} (k : (rootGraph Q Z).ConnectedComponent) : Set (Vec Q) :=
  Subtype.val '' k.supp

theorem rootsOfComponent_isComp {Z : Set (Vec Q)} (k : (rootGraph Q Z).ConnectedComponent) :
    IsCompS Q Z (rootsOfComponent k) := by
  let G := rootGraph Q Z
  have hsub : rootsOfComponent k ⊆ Z := by rintro _ ⟨a, _, rfl⟩; exact a.property
  refine ⟨hsub, k.nonempty_supp.image _, ?_, ?_⟩
  · rintro _ ⟨a,ha,rfl⟩ b hb e
    exact ⟨⟨b,hb⟩, k.mem_supp_of_adj_mem_supp ha (show G.Adj a ⟨b,hb⟩ from e), rfl⟩
  · intro D hD hn hclose
    obtain ⟨v,hv⟩ := hn
    obtain ⟨a,ha,ea⟩ := hD hv
    apply Set.Subset.antisymm hD
    rintro _ ⟨b,hb,rfl⟩
    exact (reachable_closed (P := fun u : Z => u ∈ k.supp ∧ u.val ∈ D)
      (fun x y hx e => by
        have hy := k.mem_supp_of_adj_mem_supp hx.1 e
        exact ⟨hy,hclose _ hx.2 _ ⟨y,hy,rfl⟩ e⟩)
      ⟨ha,ea ▸ hv⟩ (k.reachable_of_mem_supp ha hb)).2

theorem component_stable_of_fixed {Z C : Set (Vec Q)} (hc : IsCompS Q Z C)
    (s : Vec Q → Vec Q) (hs : Set.MapsTo s Z Z)
    (hj : ∀ a b, Jn Q a b → Jn Q (s a) (s b))
    {a : Vec Q} (ha : a ∈ C) (hf : s a = a) : Set.MapsTo s C C := by
  intro b hb
  exact reachable_closed (P := fun c : C => s c ∈ C)
    (fun c e hm hadj => hc.2.2.1 _ hm _ (hs (hc.1 e.property)) (hj _ _ hadj))
    (show s a ∈ C by rw [hf]; exact ha) (component_connected hc ⟨a,ha⟩ ⟨b,hb⟩)

theorem gr_adj (i j : Q.B) : (DGRM.Gr Q).Adj i j ↔ Jn Q (simpleRoot i) (simpleRoot j) := by
  have hs : Function.Injective (simpleRoot : Q.B → Vec Q) := fun _ _ => U01Aux.simpleRoot_inj Q
  change (i ≠ j ∧ (bf Q (simpleRoot i) (simpleRoot j) ≠ 0 ∨ bf Q (simpleRoot j) (simpleRoot i) ≠ 0)) ↔ (_ ≠ _ ∧ _)
  rw [hs.ne_iff, show bf Q (simpleRoot j) (simpleRoot i) = bf Q (simpleRoot i) (simpleRoot j) from F16.Glue.geometricForm_comm _ _]
  tauto

theorem gr_br (i : Q.B) : Br Q i ↔ ((DGRM.Gr Q).neighborSet i).ncard = 3 := by
  have hi : {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0} = (DGRM.Gr Q).neighborSet i := by
    ext j
    change (_ ∧ _) ↔ (i ≠ j ∧ (bf Q (simpleRoot i) (simpleRoot j) ≠ 0 ∨ bf Q (simpleRoot j) (simpleRoot i) ≠ 0))
    rw [show bf Q (simpleRoot j) (simpleRoot i) = bf Q (simpleRoot i) (simpleRoot j) from F16.Glue.geometricForm_comm _ _]
    simp [ne_comm]
  unfold Br
  rw [hi]

theorem has_diagram_embedding (ds : DSYS.DSYS_A) (X : Set (Vec Q)) (y : Q.G)
    {Z : Set (Vec Q)} (hZ : Z = Smp Q (PS Q y (RP Q X))) :
    ∃ e : rootGraph Q Z →g DGRM.Gr Q, Function.Injective e := by
  classical
  obtain ⟨g,I,hI,_⟩ := ds Q X y
  have hex (a : Z) : ∃ i : Q.B, grp Q g (simpleRoot i) = a.val := by
    obtain ⟨i,_,hi⟩ := (hZ.trans hI).le a.property
    exact ⟨i,hi⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun a b he => Subtype.ext ((hf a).symm.trans ((congrArg (fun i => grp Q g (simpleRoot i)) he).trans (hf b)))
  refine ⟨⟨f, ?_⟩, hinj⟩
  intro a b hab
  apply (gr_adj _ _).2
  refine ⟨fun h => hab.1 ((hf a).symm.trans ((congrArg (grp Q g) h).trans (hf b))), ?_⟩
  have hp : bf Q a.val b.val = bf Q (simpleRoot (f a)) (simpleRoot (f b)) := by
    rw [← hf a, ← hf b]
    exact F16.Glue.geometricForm_geometricRepresentation Q.cs g _ _
  exact fun h => hab.2 (hp.trans h)

def inclusionHom {C Z : Set (Vec Q)} (h : C ⊆ Z) : rootGraph Q C →g rootGraph Q Z :=
  ⟨Set.inclusion h, fun e => e⟩

theorem degree_le {V : Type*} {G : SimpleGraph V} (e : G →g DGRM.Gr Q) (he : Function.Injective e)
    (v : V) : (G.neighborSet v).ncard ≤ ((DGRM.Gr Q).neighborSet (e v)).ncard :=
  Set.ncard_le_ncard_of_injOn e (fun _ h => e.map_rel h) he.injOn

theorem component_tree (dg : DGRM.DGRM_A) {Z C : Set (Vec Q)} (hc : IsCompS Q Z C)
    (e : rootGraph Q Z →g DGRM.Gr Q) (he : Function.Injective e) : (rootGraph Q C).IsTree :=
  ⟨component_connected hc, SimpleGraph.IsAcyclic.comap (e.comp (inclusionHom hc.1))
    (he.comp (Set.inclusion_injective hc.1)) (dg Q).1.isAcyclic⟩

theorem graph_neighbor_ncard {C : Set (Vec Q)} (b : C) :
    ((rootGraph Q C).neighborSet b).ncard = {y | y ∈ C ∧ Jn Q b.val y}.ncard := by
  have he : Subtype.val '' ((rootGraph Q C).neighborSet b) = {y | y ∈ C ∧ Jn Q b.val y} := by
    ext x
    constructor
    · rintro ⟨v,h,rfl⟩; exact ⟨v.property,h⟩
    · rintro ⟨hx,h⟩; exact ⟨⟨x,hx⟩, h, rfl⟩
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective]

open SimpleGraph

def cutNeighbor {C : Set (Vec Q)} (b c : C) (e : (rootGraph Q C).Adj b c) : ↥(C \ {b.val}) :=
  ⟨c, c.property, fun h => e.1 (Set.mem_singleton_iff.mp h).symm⟩

def armComponent {C : Set (Vec Q)} (b c : C) (e : (rootGraph Q C).Adj b c) : Set (Vec Q) :=
  rootsOfComponent ((rootGraph Q (C \ {b.val})).connectedComponentMk (cutNeighbor b c e))

theorem path_length {V : Type*} {G : SimpleGraph V} (ht : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q,hq,hl⟩ := ht.connected.exists_path_of_dist u v
  have h := (ht.isAcyclic.subsingleton_path u v).elim (⟨p,hp⟩ : G.Path u v) ⟨q,hq⟩
  exact (congrArg Walk.length (Subtype.mk.inj h)).trans hl

theorem arm_eq_image {C : Set (Vec Q)} (ht : (rootGraph Q C).IsTree)
    (b c : C) (e : (rootGraph Q C).Adj b c) :
    armComponent b c e = Subtype.val '' {v | (rootGraph Q C).dist c v < (rootGraph Q C).dist b v} := by
  classical
  let G := rootGraph Q C
  let T := C \ {b.val}
  let H := rootGraph Q T
  let t : T := cutNeighbor b c e
  let f : H →g G := inclusionHom Set.sdiff_subset
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hr : H.Reachable v t := ConnectedComponent.exact hv
    obtain ⟨p,hp⟩ := hr.exists_isPath
    let q := p.map f
    have hq : q.IsPath := hp.map (Set.inclusion_injective Set.sdiff_subset)
    have hb : b ∉ q.support := by
      rw [Walk.support_map]
      rintro h
      obtain ⟨u,_,hu⟩ := List.mem_map.mp h
      exact u.property.2 (congrArg Subtype.val hu)
    have hc : G.dist (f v) c = q.length := (path_length ht hq).symm
    have et : G.Adj (f t) b := e.symm
    have hd : (q.concat et).length = G.dist (f v) b := path_length ht (hq.concat hb et)
    refine ⟨f v, ?_, rfl⟩
    change G.dist c (f v) < G.dist b (f v)
    rw [SimpleGraph.dist_comm (G := G) (u := c) (v := _), SimpleGraph.dist_comm (G := G) (u := b) (v := _), hc, ← hd]
    exact (q.length_concat et) ▸ Nat.lt_succ_self _
  · rintro ⟨v,hv,rfl⟩
    change G.dist c v < G.dist b v at hv
    rw [SimpleGraph.dist_comm (G := G) (u := c) (v := _), SimpleGraph.dist_comm (G := G) (u := b) (v := _)] at hv
    obtain ⟨p,hp,hl⟩ := ht.connected.exists_path_of_dist v c
    have hb : b ∉ p.support := by
      intro hb
      have ha := SimpleGraph.dist_le (p.takeUntil b hb)
      have hh := p.length_takeUntil_le_length hb
      exact (not_lt_of_ge (ha.trans (hh.trans_eq hl))) hv
    let S : Set C := {b}ᶜ
    have hS : ∀ u ∈ p.support, u ∈ S := fun u hu h => hb ((Set.mem_singleton_iff.mp h) ▸ hu)
    let f' : G.induce S →g H := {
      toFun := fun u => ⟨u.val.val,u.val.property, fun h => u.property (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
      map_rel' := fun h => h }
    let v' : T := f' ⟨v, hS _ p.start_mem_support⟩
    have hr : H.Reachable v' t := (p.induce S hS).reachable.map f'
    exact ⟨v', ConnectedComponent.sound hr, rfl⟩

theorem odd_arms_iff {C : Set (Vec Q)} (ht : (rootGraph Q C).IsTree) (b : C) :
    (∀ D, IsCompS Q (C \ {b.val}) D → Odd D.ncard) ↔
      ∀ c, (rootGraph Q C).Adj b c → Odd {v | (rootGraph Q C).dist c v < (rootGraph Q C).dist b v}.ncard := by
  constructor
  · intro h c e
    have hp := h _ (rootsOfComponent_isComp ((rootGraph Q (C \ {b.val})).connectedComponentMk (cutNeighbor b c e)))
    change Odd (armComponent b c e).ncard at hp
    rwa [arm_eq_image ht, Set.ncard_image_of_injective _ Subtype.val_injective] at hp
  · intro h D hD
    have hex : ∃ c : C, c.val ∈ D ∧ (rootGraph Q C).Adj b c := by
      by_contra! hn
      obtain ⟨a,ha⟩ := hD.2.1
      have haC := (hD.1 ha).1
      have reach := ht.connected (⟨a,haC⟩ : C) b
      have hb : b.val ∈ D := reachable_closed (P := fun x : C => x.val ∈ D)
        (fun u v hu e => by
          by_cases hv : v = b
          · subst v; exact (hn u hu (jn_symm e)).elim
          · exact hD.2.2.1 _ hu _ ⟨v.property, fun he => hv (Subtype.ext (Set.mem_singleton_iff.mp he))⟩ e)
        ha reach
      exact (hD.1 hb).2 rfl
    obtain ⟨c,hc,e⟩ := hex
    have hmem : c.val ∈ armComponent b c e := ⟨cutNeighbor b c e,rfl,rfl⟩
    have eq := component_eq_of_inter hD (rootsOfComponent_isComp _) hc hmem
    change D = armComponent b c e at eq
    rw [eq, arm_eq_image ht, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact h c e

open Classical in
noncomputable def signAt {V : Type*} (A : Set V) (v : V) : ℤ := if v ∈ A then -1 else 1

open Classical in
noncomputable def weight {V : Type*} (s : V → V) (A : Set V) (v : V) : ℤ :=
  if s v = v then signAt A v else 0

noncomputable def score {V : Type*} (s : V → V) (A C : Set V) : ℤ :=
  ({v | v ∈ C ∧ s v = v ∧ v ∉ A}.ncard : ℤ) - {v | v ∈ C ∧ s v = v ∧ v ∈ A}.ncard

theorem ncard_filter {V : Type*} (S : Set V) [Fintype S] (p : V → Prop) [DecidablePred p] :
    {v | v ∈ S ∧ p v}.ncard = (Finset.univ.filter (fun v : S => p v.val)).card := by
  let T := Finset.univ.filter (fun v : S => p v.val)
  have h : {v | v ∈ S ∧ p v} = Subtype.val '' (↑T : Set S) := by
    ext x
    constructor
    · rintro ⟨hx,hp⟩
      exact ⟨⟨x,hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,(Finset.mem_filter.mp hu).2⟩
  rw [h, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

theorem score_eq_sum {V : Type*} (s : V → V) (A C : Set V) [Fintype C] :
    score s A C = ∑ x : C, weight s A x.val := by
  classical
  unfold score
  rw [ncard_filter C (fun x => s x = x ∧ x ∉ A), ncard_filter C (fun x => s x = x ∧ x ∈ A)]
  calc
    _ = (∑ x : C, if s x = x.val ∧ x.val ∉ A then (1:ℤ) else 0) -
        ∑ x : C, if s x = x.val ∧ x.val ∈ A then (1:ℤ) else 0 := by simp
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : s x = x.val <;> by_cases ha : x.val ∈ A <;> simp [weight, signAt, hx, ha]

theorem score_partition {Z : Set (Vec Q)} [Fintype Z] (s : Vec Q → Vec Q) (A : Set (Vec Q))
    [Fintype (rootGraph Q Z).ConnectedComponent] :
    score s A Z = ∑ k : (rootGraph Q Z).ConnectedComponent, score s A (rootsOfComponent k) := by
  classical
  let G := rootGraph Q Z
  rw [score_eq_sum, ← Fintype.sum_fiberwise G.connectedComponentMk (fun x : Z => weight s A x.val)]
  apply Finset.sum_congr rfl
  intro k _
  let e : {x : Z // G.connectedComponentMk x = k} ≃ rootsOfComponent k := {
    toFun := fun u => ⟨u.val.val, u.val, u.property, rfl⟩
    invFun := fun v =>
      ⟨⟨v.val,(rootsOfComponent_isComp k).1 v.property⟩, by
        obtain ⟨⟨a,ha⟩,hm,he⟩ := v.property
        have hv : (⟨v.val,(rootsOfComponent_isComp k).1 v.property⟩ : Z) = ⟨a,ha⟩ := Subtype.ext he.symm
        exact (congrArg G.connectedComponentMk hv).trans ((k.mem_supp_iff _).mp hm)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let instRoots := Fintype.ofEquiv _ e
  rw [score_eq_sum]
  exact e.sum_comp (fun x => weight s A x.val)

theorem component_degree_data (dg : DGRM.DGRM_A) {Z C : Set (Vec Q)}
    (hc : IsCompS Q Z C) (e : rootGraph Q Z →g DGRM.Gr Q) (he : Function.Injective e) :
    (∀ v, ((rootGraph Q C).neighborSet v).ncard ≤ 3) ∧
    (∀ u v, ((rootGraph Q C).neighborSet u).ncard = 3 →
      ((rootGraph Q C).neighborSet v).ncard = 3 → u = v) := by
  let f := e.comp (inclusionHom hc.1)
  have hf : Function.Injective f := he.comp (Set.inclusion_injective hc.1)
  have hle := degree_le f hf
  have hmax := (dg Q).2.1
  refine ⟨fun v => (hle v).trans (hmax _), fun u v hu hv => hf ?_⟩
  exact (dg Q).2.2.1 _ _
    ((gr_br _).2 (le_antisymm (hmax _) (hu ▸ hle u)))
    ((gr_br _).2 (le_antisymm (hmax _) (hv ▸ hle v)))

theorem odd_unique (dg : DGRM.DGRM_A) {Z C D : Set (Vec Q)} {b c : Vec Q}
    (e : rootGraph Q Z →g DGRM.Gr Q) (he : Function.Injective e)
    (hC : OddShape Q Z C b) (hD : OddShape Q Z D c) : b = c ∧ C = D := by
  have hb {T : Set (Vec Q)} {a : Vec Q} (h : OddShape Q Z T a) :
      Br Q (e ⟨a,h.1.1 h.2.1⟩) := by
    let f := e.comp (inclusionHom h.1.1)
    let u : T := ⟨a,h.2.1⟩
    have hl := degree_le f (he.comp (Set.inclusion_injective h.1.1)) u
    rw [graph_neighbor_ncard, show {y | y ∈ T ∧ Jn Q u.val y}.ncard = 3 from h.2.2.1] at hl
    exact (gr_br _).2 (le_antisymm ((dg Q).2.1 _) hl)
  have hn := (dg Q).2.2.1 _ _ (hb hC) (hb hD)
  have heq : b = c := congrArg Subtype.val (he hn)
  exact ⟨heq, component_eq_of_inter hC.1 hD.1 hC.2.1 (heq ▸ hD.2.1)⟩

theorem component_score (dc : DCOL.DCOL_A) (dg : DGRM.DGRM_A)
    {Z C : Set (Vec Q)} [Fintype C] (hc : IsCompS Q Z C)
    (e : rootGraph Q Z →g DGRM.Gr Q) (he : Function.Injective e)
    (s : Vec Q → Vec Q) (A : Set (Vec Q))
    (hi : Function.Involutive s) (hs : Set.MapsTo s Z Z)
    (hj : ∀ a b, Jn Q (s a) (s b) ↔ Jn Q a b)
    (hEven : Set.MapsTo s C C → Even C.ncard)
    (halt : ∀ x ∈ Z, ∀ y ∈ Z, s x = x → s y = y → Jn Q x y → (x ∈ A ↔ y ∉ A))
    (w : Q.G)
    (hodd : ∀ b, OddShape Q Z C b → (OddAt Q Z C w b ↔ ∀ c ∈ C, s c = c)) :
    ((¬∃ b, OddAt Q Z C w b) → score s A C = 0) ∧
    ∀ b, OddAt Q Z C w b → score s A C = -2 * signAt A b := by
  classical
  let G := rootGraph Q C
  have ht := component_tree dg hc e he
  obtain ⟨hd,hu⟩ := component_degree_data dg hc e he
  by_cases stable : Set.MapsTo s C C
  · let κ : Equiv.Perm C := {
      toFun := fun x => ⟨s x,stable x.property⟩
      invFun := fun x => ⟨s x,stable x.property⟩
      left_inv := fun x => Subtype.ext (hi x)
      right_inv := fun x => Subtype.ext (hi x) }
    have hfixed : κ = 1 ↔ ∀ c ∈ C, s c = c := by
      constructor
      · intro h c hm
        exact congrArg (fun k : Equiv.Perm C => (k ⟨c,hm⟩).val) h
      · intro h
        exact Equiv.ext fun x => Subtype.ext (h _ x.property)
    have hk (x : C) : κ x = x ↔ s x.val = x.val := Subtype.ext_iff
    have hscol := dc C G ht hd hu κ (fun a b => hj a b)
      (fun a => Subtype.ext (hi a)) (by simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hEven stable)
      (fun v => signAt A v.val)
      (fun v => by by_cases h : v.val ∈ A <;> simp [signAt,h])
      (fun a b ha hb hab => by
        have h := halt a (hc.1 a.property) b (hc.1 b.property) ((hk a).1 ha) ((hk b).1 hb) hab
        by_cases hA : a.val ∈ A
        · simp [signAt, hA, h.mp hA]
        · have hB : b.val ∈ A := by by_contra hh; exact hA (h.mpr hh)
          simp [signAt,hA,hB])
    constructor
    · intro hn
      have hz := hscol.2 (by
        rintro ⟨b,hb,harms,hid⟩
        have ho : OddShape Q Z C b.val :=
          ⟨hc,b.property,(graph_neighbor_ncard b).symm.trans hb,(odd_arms_iff ht b).2 harms⟩
        exact hn ⟨b.val,(hodd _ ho).2 (hfixed.1 hid)⟩)
      rw [score_eq_sum]
      rw [Finset.sum_filter] at hz
      refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) hz
      by_cases h : κ x = x
      · simp [weight, h, (hk x).1 h]
      · have hx : s x.val ≠ x.val := fun hh => h ((hk x).2 hh)
        simp [weight, h, hx]
    · intro b hb
      have hall := (hodd b hb.1).1 hb
      let v : C := ⟨b,hb.1.2.1⟩
      have hsum := hscol.1 v ((graph_neighbor_ncard v).trans hb.1.2.2.1)
        ((odd_arms_iff ht v).1 hb.1.2.2.2) (hfixed.2 hall)
      rw [score_eq_sum]
      calc
        _ = ∑ x : C, signAt A x.val := Finset.sum_congr rfl (fun x _ => ite_eq_left (hall x x.property))
        _ = _ := hsum
  · have hnf (a : C) : s a.val ≠ a.val := fun hf => stable
        (component_stable_of_fixed hc s hs (fun x y => (hj x y).2) a.property hf)
    constructor
    · intro _
      rw [score_eq_sum]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right (hnf x)
    · intro b hb
      exact (hnf ⟨b,hb.1.2.1⟩ ((hodd _ hb.1).1 hb b hb.1.2.1)).elim

end HXDZSMAux

open HXDZSMAux SimpleGraph

theorem DZSM.unitProof_DZSM : DZSM.UNIT_DZSM := by
  classical
  intro ds dm dc dg db color Q F q w hq hw d hd hch Z hZ halt
  obtain ⟨_, _, hi, hiso, ⟨g,_,hg⟩, hm, _, _⟩ := dm Q F q hq
  obtain ⟨hfix, _, _, hzero, z, hz, hdecomp⟩ := dc Q F q w hq hw d hd hch
  let y := RSIDE.xw Q F (DIMC.mid Q)
  let X := {x | HXRF.grp Q w x = x ∨ HXRF.grp Q w x = -x}
  let s := DIMC.sig Q F q
  let A := DIMC.MidA Q F q
  have heq : Z = DIMC.Smp Q (DIMC.PS Q y (DIMC.RP Q X)) := hZ.trans hzero
  have hs : Set.MapsTo s Z Z := star_maps_zero hZ hi hm hfix
  have hj (a b) : DIMC.Jn Q (s a) (s b) ↔ DIMC.Jn Q a b := by
    unfold DIMC.Jn
    rw [show HXRF.bf Q (s a) (s b) = _ from hiso a b]
    exact and_congr_left' (Function.Involutive.injective hi).ne_iff
  have hzloc : LocalAt Q Z z := fun x h => hz x (fun a ha haz => h a (hZ ▸ ⟨ha,haz⟩))
  obtain ⟨e,he⟩ := has_diagram_embedding ds.1 X y heq
  have hf : Z.Finite := heq ▸ subsystem_finite ds.1 X y
  let instZ := hf.fintype
  let G := rootGraph Q Z
  let instComp : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hod {C : Set (Vec Q)} {b : Vec Q} (h : DIMC.OddShape Q Z C b) :
      DIMC.OddAt Q Z C w b ↔ ∀ c ∈ C, s c = c :=
    oddAt_iff_fixed ds db F q w y X heq hs ⟨g,hg⟩ z hzloc hdecomp h
  have hsc (k : G.ConnectedComponent) :
      ((¬∃ b, DIMC.OddAt Q Z (rootsOfComponent k) w b) → score s A (rootsOfComponent k) = 0) ∧
      ∀ b, DIMC.OddAt Q Z (rootsOfComponent k) w b → score s A (rootsOfComponent k) = -2 * signAt A b := by
    have hc := rootsOfComponent_isComp k
    let instRoots := (hf.subset hc.1).fintype
    exact component_score color dg hc e he s A hi hs hj
      (fun h => even_of_star_stable ds F q w y hc heq h ⟨g,hg⟩ z hzloc hdecomp)
      halt w (fun _ h => hod h)
  change ((¬∃ C b, DIMC.OddAt Q Z C w b) → score s A Z = 0) ∧
    ∀ C b, DIMC.OddAt Q Z C w b →
      (b ∈ A → score s A Z = 2) ∧ (b ∉ A → score s A Z = -2) ∧
      ∀ x ∈ C, (x = b ∨ DIMC.Jn Q b x) → s x = x
  constructor
  · intro hn
    rw [score_partition]
    exact Finset.sum_eq_zero fun k _ => (hsc k).1 (fun ⟨b,hb⟩ => hn ⟨_,b,hb⟩)
  · intro C b hb
    let u : Z := ⟨b,hb.1.1.1 hb.1.2.1⟩
    let k := G.connectedComponentMk u
    have hmemb : b ∈ rootsOfComponent k := ⟨u,rfl,rfl⟩
    have hC := component_eq_of_inter (rootsOfComponent_isComp k) hb.1.1 hmemb hb.1.2.1
    have hscore : score s A Z = -2 * signAt A b := by
      rw [score_partition, Finset.sum_eq_single k]
      · exact (hsc k).2 b (hC ▸ hb)
      · intro l _ hne
        apply (hsc l).1
        rintro ⟨c,hc⟩
        obtain ⟨hbc,_⟩ := odd_unique dg e he hc.1 hb.1
        have hm : b ∈ rootsOfComponent l := hbc ▸ hc.1.2.1
        obtain ⟨a,ha,ea⟩ := hm
        have hu : a = u := Subtype.ext ea
        exact hne (((ConnectedComponent.mem_supp_iff l a).mp ha).symm.trans (congrArg G.connectedComponentMk hu))
      · simp
    refine ⟨fun h => ?_, fun h => ?_, fun x hx _ => (hod hb.1).1 hb x hx⟩ <;> simpa [signAt,h] using hscore

namespace HXDCNTAux

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

theorem phi_eq (Q : CoxFactor) (q : Q.B →₀ ℝ) : RSD.PhiG Q q = RP Q {q} := by
  ext g
  simp [RSD.PhiG, RP]

theorem dl_sub (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) {a : Q.B →₀ ℝ} (h : a ∈ Dl Q F q) : a ∈ RSD.PhiG Q q :=
  h.1.1

theorem dl_finite (hs : DSYS.UNIT_DSYS) (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) : (Dl Q F q).Finite := by
  obtain ⟨g, I0, h, -⟩ := hs.1 Q {q} (xw Q F (mid Q))
  unfold Dl
  rw [phi_eq, h]
  exact (Finset.finite_toSet I0).image _

theorem split_card {V : Type} {S : Set V} (hS : S.Finite) (p r : V → Prop) (q : V → Prop)
    (hp : ∀ a ∈ S, p a → r a) :
    {a | a ∈ S ∧ r a ∧ q a}.ncard = {a | (a ∈ S ∧ p a) ∧ q a}.ncard + {a | (a ∈ S ∧ ¬ p a) ∧ r a ∧ q a}.ncard := by
  have e : {a | a ∈ S ∧ r a ∧ q a} = {a | (a ∈ S ∧ p a) ∧ q a} ∪ {a | (a ∈ S ∧ ¬ p a) ∧ r a ∧ q a} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : p a
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨h1, h⟩, h2, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, -⟩, h2, h3⟩)
      · exact ⟨h1, hp a h1 h2, h3⟩
      · exact ⟨h1, h2, h3⟩
  rw [e]
  refine Set.ncard_union_eq ?_ (hS.subset fun a h => h.1.1) (hS.subset fun a h => h.1.1)
  rw [Set.disjoint_left]
  rintro a ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩
  exact h2 h1

theorem two_card {V : Type} {S : Set V} (hS : S.Finite) (q : V → Prop) :
    S.ncard = {a | a ∈ S ∧ ¬ q a}.ncard + {a | a ∈ S ∧ q a}.ncard := by
  have e : S = {a | a ∈ S ∧ ¬ q a} ∪ {a | a ∈ S ∧ q a} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  conv_lhs => rw [e]
  refine Set.ncard_union_eq ?_ (hS.subset fun a h => h.1) (hS.subset fun a h => h.1)
  rw [Set.disjoint_left]
  rintro a ⟨-, h1⟩ ⟨-, h2⟩
  exact h1 h2

theorem bf_grp (Q : CoxFactor) (g : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q g x) (grp Q g y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

/-- A simple root of a subsystem with three neighbours gives a branch node of the diagram. -/
theorem branch_of (hs : DSYS.UNIT_DSYS) (hg : DGRM.DGRM_A) (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (y : Q.G)
    (C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ) (hC : C ⊆ Smp Q (PS Q y (RP Q X))) (hb : b ∈ C)
    (h3 : {x | x ∈ C ∧ Jn Q b x}.ncard = 3) : ∃ i, Br Q i := by
  classical
  obtain ⟨g, I0, h, -⟩ := hs.1 Q X y
  have hb' := hC hb
  rw [h] at hb'
  obtain ⟨i, -, hi⟩ := hb'
  refine ⟨i, ?_⟩
  have hi : grp Q g (simpleRoot i) = b := hi
  let N : Set Q.B := {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}
  change N.ncard = 3
  apply le_antisymm
  · refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) ((hg Q).2.1 i)
    rintro j ⟨h1, h2⟩
    change (DGRM.Gr Q).Adj i j
    unfold DGRM.Gr
    rw [SimpleGraph.fromRel_adj]
    exact ⟨h1.symm, Or.inl h2⟩
  · rw [← h3]
    have sub : {x | x ∈ C ∧ Jn Q b x} ⊆ (fun j => grp Q g (simpleRoot j)) '' N := by
      rintro x ⟨hx, hne, hx2⟩
      have hx' := hC hx
      rw [h] at hx'
      obtain ⟨j, -, hj⟩ := hx'
      have hj : grp Q g (simpleRoot j) = x := hj
      refine ⟨j, ⟨?_, ?_⟩, hj⟩
      · rintro rfl
        exact hne (hi.symm.trans hj)
      · rw [← hi, ← hj, bf_grp] at hx2
        exact hx2
    exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

end HXDCNTAux

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open DIMC

theorem DCNT.unitProof_DCNT : DCNT.UNIT_DCNT := by
  classical
  intro sys ma mb chd alt trc brf grm zsm mdf Q F L u z hn hq d hd hin T hT hR hN t ht hv k r hr
  have hell := brf.1 Q L u z hn
  obtain ⟨c1, c2, c3, c4, -⟩ := chd Q F _ _ hq hell d hd hin
  obtain ⟨-, -, -, a4, a5⟩ := alt Q F _ _ hq hell T hT hR hN t ht _ rfl
  have tr := trc Q F _ _ hq hell
  have bl := brf.2 Q F L u z (xw Q F (mid Q)) hn
  obtain ⟨e, he, hre, hr2⟩ := c2 k r hr
  have mA := ma Q F _ hq
  have hfin := HXDCNTAux.dl_finite sys Q F (qv Q L z)
  set q := qv Q L z with hqdef
  set w := vpr Q u z with hwdef
  have perp : ∀ a ∈ Dl Q F q, bf Q a d = 0 → bf Q a (∑ a ∈ T, t a • Mv Q F a) = 0 := by
    intro a ha h0
    by_contra hne
    exact hd.2 a (HXDCNTAux.dl_sub Q F q ha) ⟨_, hv.1, hne⟩ h0
  have h1 : {i | r i ∈ FRC.C0v Q F} = {i | e i ∉ MidA Q F q} := by
    ext i
    obtain ⟨hi1, hi2, hi3⟩ := hr2 i
    simp only [Set.mem_setOf_eq]
    rw [mb Q F q hq (r i) hi1 hi2]
    constructor
    · intro h hA
      exact (hi3 _ (mA.1 hA)).2 rfl (h _ hA)
    · intro h a ha
      by_contra hne
      exact h (((hi3 a (mA.1 ha)).1 hne) ▸ ha)
  have h2 : {i | e i ∉ MidA Q F q}.ncard = {a | (a ∈ Dl Q F q ∧ bf Q a d ≠ 0) ∧ a ∉ MidA Q F q}.ncard := by
    rw [← Set.ncard_image_of_injective _ he]
    congr 1
    ext a
    have hra : a ∈ Set.range e ↔ a ∈ Dl Q F q ∧ bf Q a d ≠ 0 := by rw [hre]; rfl
    simp only [Set.mem_image, Set.mem_setOf_eq]
    rw [← hra]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  have h3 := HXDCNTAux.two_card (hfin.subset (fun a h => h.1 : {a | a ∈ Dl Q F q ∧ bf Q a d ≠ 0} ⊆ _)) (fun a => a ∈ MidA Q F q)
  have h4 := HXDCNTAux.split_card hfin (fun a => bf Q a d ≠ 0) (fun a => sig Q F q a = a) (fun a => a ∉ MidA Q F q) c1
  have h5 := HXDCNTAux.split_card hfin (fun a => bf Q a d ≠ 0) (fun a => sig Q F q a = a) (fun a => a ∈ MidA Q F q) c1
  simp only [not_not] at h4 h5
  obtain ⟨z1, z2⟩ := zsm Q F q w hq hell d hd hin _ rfl (fun x hx y hy sx sy hj =>
    a5 x hx.1 y hy.1 (perp x hx.1 hx.2) (perp y hy.1 hy.2) sx sy hj)
  rw [← c4] at bl
  set Z : Set (Q.B →₀ ℝ) := {a | a ∈ Dl Q F q ∧ bf Q a d = 0} with hZ
  have key : ({a | a ∈ Z ∧ sig Q F q a = a ∧ a ∉ MidA Q F q}.ncard : ℤ) - {a | a ∈ Z ∧ sig Q F q a = a ∧ a ∈ MidA Q F q}.ncard =
      (if ∃ C b, OddAt Q Z C w b then (if ∃ b, Br Q b ∧ InJ Q F b then (-2 : ℤ) else 2) else 0) := by
    by_cases hodd : ∃ C b, OddAt Q Z C w b
    · rw [if_pos hodd]
      obtain ⟨C, b1, hob⟩ := hodd
      obtain ⟨y1, y2, y3⟩ := z2 C b1 hob
      obtain ⟨⟨⟨hCZ, -, -, -⟩, hbC, hb3, -⟩, -⟩ := hob
      obtain ⟨b, hb⟩ := HXDCNTAux.branch_of sys grm Q _ _ C b1 (c4 ▸ hCZ) hbC hb3
      obtain ⟨x0, x1, x2, n01, n02, n12, hx⟩ := Set.ncard_eq_three.1 hb3
      have m0 : x0 ∈ C ∧ Jn Q b1 x0 := by
        have : x0 ∈ {x | x ∈ C ∧ Jn Q b1 x} := by rw [hx]; simp
        exact this
      have m1 : x1 ∈ C ∧ Jn Q b1 x1 := by
        have : x1 ∈ {x | x ∈ C ∧ Jn Q b1 x} := by rw [hx]; simp
        exact this
      have m2 : x2 ∈ C ∧ Jn Q b1 x2 := by
        have : x2 ∈ {x | x ∈ C ∧ Jn Q b1 x} := by rw [hx]; simp
        exact this
      have mm : ∀ s : Fin 3, (![x0, x1, x2] s) ∈ C ∧ Jn Q b1 (![x0, x1, x2] s) := by
        intro s
        fin_cases s
        · exact m0
        · exact m1
        · exact m2
      have inj : Function.Injective ![x0, x1, x2] := by
        intro s s' h
        fin_cases s <;> fin_cases s' <;> first | rfl | (exfalso; first | exact n01 h | exact n02 h | exact n12 h | exact n01 h.symm | exact n02 h.symm | exact n12 h.symm)
      have hbZ := hCZ hbC
      have sb : sig Q F q b1 = b1 := y3 b1 hbC (Or.inl rfl)
      have sz : ∀ s, sig Q F q (![x0, x1, x2] s) = ![x0, x1, x2] s := fun s => y3 _ (mm s).1 (Or.inr (mm s).2)
      have fin := mdf Q F b hb q hq b1 hbZ.1 ![x0, x1, x2] inj (fun s => (hCZ (mm s).1).1) (fun s => (mm s).2) sb sz
        (fun a ha => ⟨fun hne => a4 a ha b1 hbZ.1 (perp _ hbZ.1 hbZ.2) hne,
          fun s hne => a4 a ha _ (hCZ (mm s).1).1 (perp _ (hCZ (mm s).1).1 (hCZ (mm s).1).2) hne⟩)
        (fun s => a5 b1 hbZ.1 _ (hCZ (mm s).1).1 (perp _ hbZ.1 hbZ.2) (perp _ (hCZ (mm s).1).1 (hCZ (mm s).1).2) sb (sz s) (mm s).2)
      by_cases hA : b1 ∈ MidA Q F q
      · rw [y1 hA, if_neg]
        rintro ⟨b', hb', hj⟩
        have : b' = b := (grm Q).2.2.1 b' b hb' hb
        exact (fin.1 hA) (this ▸ hj)
      · rw [y2 hA, if_pos]
        refine ⟨b, hb, ?_⟩
        by_contra hj
        exact hA (fin.2 hj)
    · rw [if_neg hodd]
      exact z1 hodd
  rw [← key, c3] at bl
  rw [h1, h2]
  rw [h4, h5] at tr
  have hz4 : {a | (a ∈ Dl Q F q ∧ bf Q a d = 0) ∧ sig Q F q a = a ∧ a ∉ MidA Q F q} = {a | a ∈ Z ∧ sig Q F q a = a ∧ a ∉ MidA Q F q} := rfl
  have hz5 : {a | (a ∈ Dl Q F q ∧ bf Q a d = 0) ∧ sig Q F q a = a ∧ a ∈ MidA Q F q} = {a | a ∈ Z ∧ sig Q F q a = a ∧ a ∈ MidA Q F q} := rfl
  rw [hz4, hz5] at tr
  simp only [Set.mem_setOf_eq] at h3
  rw [h3] at bl
  push_cast at bl tr
  omega

namespace HXDIMCHAux

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem bf_grp (Q : CoxFactor) (g : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q g x) (grp Q g y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

theorem grp_mul (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) : grp Q (a * b) x = grp Q a (grp Q b x) := by
  unfold grp
  rw [map_mul]
  rfl

theorem grp_inv (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g⁻¹ (grp Q g x) = x := by
  rw [← grp_mul, inv_mul_cancel]
  unfold grp
  rw [map_one]
  rfl

theorem grp_inv' (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g (grp Q g⁻¹ x) = x := by
  rw [← grp_mul, mul_inv_cancel]
  unfold grp
  rw [map_one]
  rfl

theorem root_grp (Q : CoxFactor) (g : Q.G) {r : Q.B →₀ ℝ} (h : r ∈ roots Q.cs) : grp Q g r ∈ roots Q.cs := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨g * w, i, by rw [map_mul]; rfl⟩

theorem phi_grp (Q : CoxFactor) {q : Q.B →₀ ℝ} {g : Q.G} (hg : grp Q g q = q) {r : Q.B →₀ ℝ}
    (h : r ∈ RSD.PhiG Q q) : grp Q g r ∈ RSD.PhiG Q q :=
  ⟨root_grp Q g h.1, by rw [← h.2]; conv_lhs => rw [← hg]; exact bf_grp Q g r q⟩

theorem inE_iff (Q : CoxFactor) (g0 h : Q.G) (x : Q.B →₀ ℝ) :
    CHT.InE Q (h⁻¹ * g0 * h) (grp Q h⁻¹ x) ↔ CHT.InE Q g0 x := by
  unfold CHT.InE
  rw [grp_mul, grp_mul, grp_inv', ← map_neg]
  constructor
  · intro e
    have := congrArg (grp Q h) e
    rwa [grp_inv', grp_inv'] at this
  · intro e
    rw [e]

theorem inv_fix (Q : CoxFactor) {q : Q.B →₀ ℝ} {h : Q.G} (hh : grp Q h q = q) : grp Q h⁻¹ q = q := by
  conv_lhs => rw [← hh]
  exact grp_inv Q h q

/-- The chamber of the moved vector is the moved chamber. -/
theorem chE_iff (Q : CoxFactor) {q : Q.B →₀ ℝ} (g0 : Q.G) {h : Q.G} (hh : grp Q h q = q) (d x : Q.B →₀ ℝ) :
    grp Q h⁻¹ x ∈ CHT.ChE Q q (h⁻¹ * g0 * h) (grp Q h⁻¹ d) ↔ x ∈ CHT.ChE Q q g0 d := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(inE_iff Q g0 h x).1 h1, fun g hg hp => ?_⟩
    have := h2 (grp Q h⁻¹ g) (phi_grp Q (inv_fix Q hh) hg) (by rwa [bf_grp])
    rwa [bf_grp] at this
  · rintro ⟨h1, h2⟩
    refine ⟨(inE_iff Q g0 h x).2 h1, fun g hg hp => ?_⟩
    have e : g = grp Q h⁻¹ (grp Q h g) := (grp_inv Q h g).symm
    rw [e, bf_grp] at hp ⊢
    exact h2 _ (phi_grp Q hh hg) hp

theorem regE (Q : CoxFactor) {q : Q.B →₀ ℝ} (g0 : Q.G) {h : Q.G} (hh : grp Q h q = q) {d : Q.B →₀ ℝ}
    (hd : CHT.RegE Q q g0 d) : CHT.RegE Q q (h⁻¹ * g0 * h) (grp Q h⁻¹ d) := by
  refine ⟨(inE_iff Q g0 h d).2 hd.1, ?_⟩
  rintro g hg ⟨x, hx, hne⟩
  have e : g = grp Q h⁻¹ (grp Q h g) := (grp_inv Q h g).symm
  have ex : x = grp Q h⁻¹ (grp Q h x) := (grp_inv Q h x).symm
  rw [e, bf_grp]
  refine hd.2 _ (phi_grp Q hh hg) ⟨grp Q h x, ?_, by rwa [bf_grp]⟩
  rw [ex] at hx
  exact (inE_iff Q g0 h _).1 hx

theorem rays (Q : CoxFactor) {q : Q.B →₀ ℝ} (g0 : Q.G) {h : Q.G} (hh : grp Q h q = q) {d : Q.B →₀ ℝ} {k : ℕ}
    {r : Fin k → (Q.B →₀ ℝ)} (hr : CHT.IsRays Q q g0 d k r) :
    CHT.IsRays Q q (h⁻¹ * g0 * h) (grp Q h⁻¹ d) k (fun i => grp Q h⁻¹ (r i)) := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (grp Q h⁻¹) := fun x y e => by
      have := congrArg (grp Q h) e
      rwa [grp_inv', grp_inv'] at this
    exact hr.1.map' (grp Q h⁻¹) (LinearMap.ker_eq_bot.2 hinj)
  · ext x
    have ex : x = grp Q h⁻¹ (grp Q h x) := (grp_inv Q h x).symm
    rw [ex, chE_iff Q g0 hh, hr.2]
    constructor
    · rintro ⟨t, ht, e⟩
      refine ⟨t, ht, ?_⟩
      rw [e, map_sum]
      simp only [map_smul]
    · rintro ⟨t, ht, e⟩
      refine ⟨t, ht, ?_⟩
      have := congrArg (grp Q h) e
      rw [grp_inv'] at this
      rw [this, map_sum]
      simp only [map_smul, grp_inv']

end HXDIMCHAux

open F1 F16 F18 HXRF RSIDE

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem DIMCH.unitProof_DIMCH : DIMCH.UNIT_DIMCH := by
  intro hA hF hC Q F L u z hn hq d hd h hfr h' hh' T hT hR hN t ht hv k r hr
  have hh : grp Q h (qv Q L z) = qv Q L z := hfr.1
  have hell := hA Q L u z hn
  have hc := hF Q F (qv Q L z) (vpr Q u z) hq hell d hd h hfr h' hh' T hT hR t ht hv
  have hqz : qv Q L (z * h) = qv Q L z := by
    change grp Q (z * h)⁻¹ (eL Q L) = _
    rw [mul_inv_rev, HXDIMCHAux.grp_mul]
    exact HXDIMCHAux.inv_fix Q hh
  have hvz : vpr Q u (z * h) = h⁻¹ * vpr Q u z * h := by
    unfold vpr
    rw [mul_inv_rev]
    simp only [mul_assoc]
  have key := hC Q F L u (z * h) hn
  rw [hqz, hvz] at key
  refine key hq (grp Q h⁻¹ d) (HXDIMCHAux.regE Q _ hh hd) ?_ T hT hc.1 hN t ht ?_ k (fun i => grp Q h⁻¹ (r i))
    (HXDIMCHAux.rays Q _ hh hr)
  · intro x hx
    have ex : x = grp Q h⁻¹ (grp Q h x) := (HXDIMCHAux.grp_inv Q h x).symm
    rw [ex, HXDIMCHAux.chE_iff Q _ hh] at hx
    rw [ex]
    exact hfr.2 _ hx
  · have e : ∑ a ∈ T, t a • Mv Q F a = grp Q h⁻¹ (grp Q h' (∑ a ∈ T, t a • Mv Q F a)) := by
      rw [← HXDIMCHAux.grp_inv Q h (∑ a ∈ T, t a • Mv Q F a)]
      congr 1
      rw [HXDIMCHAux.grp_inv Q h, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_smul, map_smul, (hc.2 a ha).1]
    rw [e, HXDIMCHAux.chE_iff Q _ hh]
    exact hv

theorem TDIM.dimch : HXU06.CF91 → DIMCH.DIMCH_A := by
  intro hcf
  have slc := RSALL.slices
  obtain ⟨-, r1, r2⟩ := RSALL.rootSide
  obtain ⟨wa, wb⟩ := RSALL.walls hcf
  obtain ⟨fa, fb, fc⟩ := RSALL.faces
  have chf := CHALL.cells.1
  have sys := DSYS.unitProof_DSYS
  have efm := DEFM.unitProof_DEFM
  have zer := DZER.unitProof_DZER wa wb sys
  have sor := DSOR.unitProof_DSOR sys efm zer
  obtain ⟨ma, mb⟩ := DMID.unitProof_DMID slc r2 sys
  have chd := DCHD.unitProof_DCHD r2 sys ma
  have alt := DALT.unitProof_DALT slc r2 fa fb fc sys efm sor ma
  have trc := DTRC.unitProof_DTRC sys ma
  obtain ⟨kt, kc, kb⟩ := DKIT.unitProof_DKIT sys.1
  have brf := DBRF.unitProof_DBRF sys kt kb
  obtain ⟨ga, gb⟩ := DGRM.unitProof_DGRM sys kt
  have sgn := DSGN.unitProof_DSGN ga
  have mdf := DMDF.unitProof_DMDF slc sys efm ma ga (DMCL.unitProof_DMCL kt kc) sgn
  have zsm := DZSM.unitProof_DZSM sys ma chd ga gb DCOL.unitProof_DCOL
  have cnt := DCNT.unitProof_DCNT sys ma mb chd alt trc brf ga zsm mdf
  exact DIMCH.unitProof_DIMCH brf.1 chf cnt
