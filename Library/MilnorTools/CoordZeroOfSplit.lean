/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.NegativeSimpleNotPos
public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.FaceOfSummands
public import Library.MilnorTools.FrontierNotLocallyInKernel
public import Library.MilnorTools.RealOfPerps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The star property for the components of the complement of walls

HAND PROOF. The file proves `unitProof_STF`: if `CF91` holds, then each finite irreducible factor Q has the star property `STR.StarAt`. `CF91` is a hypothesis of the statement and is not proved here. It says that, in rank at least 3, each point of the root hyperplane of a positive root r at which all supporting cuts are nonnegative is in a cone of the fan whose rays are all orthogonal to r.
Notation. Σ_g is the union of the cones of the fan in the hyperplane of the positive root g. N(q) is the set of the positive roots that are negative on q. Y is a component of the complement of the walls Σ_g with g in N(q). A facet of Y is a root d of N(q) for which a point of the closure of Y is on Σ_d and on no Σ_g for another positive root g. N⁺ and N⁻ are the facets on which Y has positive or negative sign. P(Y) is the set of the positive roots outside N(q) with a wall that meets Y. E is the bilinear form of one colour class; its symmetrization is the form of the roots.
(1) Walls (`WBA.unitProof_WBA`). Σ_g is invariant under moves along the weight ω_k if g has coordinate 0 at k. If a root d is not a positive combination of two other roots with walls through a point, then Σ_d is the full hyperplane near that point.
(2) Components (`SGN.unitProof_SGN`). Y is open and convex, and a facet root has one strict sign on Y. Y is stable under moves along ω_j on the negative side of the simple root j. So a positive facet has coordinate 0 at j if Y has a point on this side.
(3) A witness point of a positive facet can be moved to the positive side of all other simple roots of the class (`HMV.unitProof_HMV`).
(4) The partial rotation c is the product of the commuting simple reflections of one class in a set A of nodes. It exchanges the two arguments of E, and −c carries walls, components and facets to those of the other class (`ROA.unitProof_ROA`, `ROC.unitProof_ROC`).
(5) A node j is removed from A by a move of q along ω_j (`DRP.unitProof_DRP`). Repeated rotation brings each positive root to a simple root of the current class (`TRM.unitProof_TRM`). If not, a finite set of positive roots is invariant, and its sum is fixed by the product of the two rotations. Such a vector is 0, but a sum of positive roots is not 0.
(6) E(d,x) ≤ 0 for d in N⁺ and x in N⁻ or P(Y) (`HHS.unitProof_HHS`), and E(d,g) = 0 for d in N⁺ and g in N⁻ (`HEQ.unitProof_HEQ`). Both proofs are inductions on the number of nodes of A and then on the number of rotations of (5). If d or x is a simple root of the class, use the coordinates. If the witness of x is on the negative side of a simple root of the class, remove that node by (5). If not, rotate by (4).
(7) Y is exactly the set on which its facet roots have their signs (`FCT.unitProof_FCT`): a general segment that leaves the closure of Y crosses one wall, and this wall is a facet. A form of Gordan's theorem comes from the separation of a finite convex hull from a subspace (`GOR.unitProof_GOR`).
(8) Move q a little to q₂, so that the positive roots orthogonal to q join N(q). Y is then cut into pieces R. By (6) the values on the positive facets and on the negative facets can be prescribed independently. This gives a point of Y in the closure of R that is orthogonal to the new negative facets G⁻(R) (`VRA.unitProof_VRA`).
(9) For each w in Y there is a piece for which the span of G⁻ contains all positive roots that are orthogonal to q and have a wall through w. An increase of the dimension of this span leads to a piece without new positive facets, and the span does not become smaller (`VCL.unitProof_VCL`).
(10) There is only one such piece: by (6) and (7) Y has a point on which all roots of P(Y) are negative, and this point is in each such piece. So by (9) the point of (8) for this piece is orthogonal to all positive roots that are orthogonal to q and have a wall that meets Y (`VEN.unitProof_VEN`). The star property follows (`STF.unitProof_STF`).

FIDELITY. This is a support file. It states no printed result of the paper. The final statement keeps the hypothesis `CF91`.
-/

namespace STF

def UNIT_STF : Prop := HXU06.CF91 → ∀ Q : F18.CoxFactor, STR.StarAt Q

end STF

namespace HRT

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `V - O`: the points that lie in no cone of the fan inside the hyperplane of a root of `N(q)`. -/
def Out (Q : CoxFactor) (q v : Q.B →₀ ℝ) : Prop := ⇑v ∉ HXU06.ZN Q (HXU06.Nq Q q)

/-- The component `Y` of `V - O` that contains `v0`, in the function space that carries the topology (`SNV.Yc` is the same set of vectors). -/
noncomputable def Yf (Q : CoxFactor) (q v0 : Q.B →₀ ℝ) : Set (Q.B → ℝ) := connectedComponentIn (HXU06.ZN Q (HXU06.Nq Q q))ᶜ ⇑v0

/-- `v` lies in the closure of the component `Y` of `v0`. -/
def InCl (Q : CoxFactor) (q v0 v : Q.B →₀ ℝ) : Prop := ⇑v ∈ closure (Yf Q q v0)

/-- The vector `g` is supported on the set of nodes `A`. -/
def Supp (Q : CoxFactor) (A : Set Q.B) (g : Q.B →₀ ℝ) : Prop := ∀ i, i ∉ A → g i = 0

/-- `N(q)` is supported on `A`. -/
def NSupp (Q : CoxFactor) (A : Set Q.B) (q : Q.B →₀ ℝ) : Prop := ∀ g ∈ HXU06.Nq Q q, Supp Q A g

/-- `Ro_A(v)`: the positive roots `g` supported on `A` with `v ∈ Σ_g` (the union of the cones of the fan inside the hyperplane of `g`). -/
def Ro (Q : CoxFactor) (A : Set Q.B) (v : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {g | IsPosRoot Q g ∧ Supp Q A g ∧ ⇑v ∈ HXU06.SigmaT Q g}

/-- `N+_A(Y)`: the roots `d ∈ N(q)` with `ε (d, .) > 0` on `Y` such that the closure of `Y` has a point `v` with `Ro_A(v) = {d}`. -/
def NP (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {d | d ∈ HXU06.Nq Q q ∧ (∃ v, InCl Q q v0 v ∧ Ro Q A v = {d}) ∧ ∀ y ∈ SNV.Yc Q q v0, 0 < epsJ F * bf Q d y}

/-- `N-_A(Y)`: the same with `ε (d, .) < 0` on `Y`. -/
def NM (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {d | d ∈ HXU06.Nq Q q ∧ (∃ v, InCl Q q v0 v ∧ Ro Q A v = {d}) ∧ ∀ y ∈ SNV.Yc Q q v0, epsJ F * bf Q d y < 0}

/-- `P_A(Y)`: the positive roots `x` supported on `A`, not in `N(q)`, whose wall `Σ_x` meets `Y`. -/
def PY (Q : CoxFactor) (A : Set Q.B) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {x | IsPosRoot Q x ∧ Supp Q A x ∧ x ∉ HXU06.Nq Q q ∧ ∃ v ∈ SNV.Yc Q q v0, ⇑v ∈ HXU06.SigmaT Q x}

/-- The other class: `J` and its complement change places, `ε` changes its sign. -/
def flip : F16.Refl → F16.Refl
  | F16.Refl.S => F16.Refl.SR
  | F16.Refl.SR => F16.Refl.S

open Classical in
/-- `c_(J ∩ A)`: the product of the reflections in the simple roots `α_j`, `j ∈ J ∩ A` (they are pairwise orthogonal, and `(α_j, α_j) = 1`). -/
noncomputable def cA (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  x - ∑ j ∈ Finset.univ.filter (fun j => j ∈ A ∧ InJ Q F j), (2 * bf Q (simpleRoot j) x) • simpleRoot j

/-- `g` is one of the `α_j`, `j ∈ J ∩ A`. -/
def AJ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (g : Q.B →₀ ℝ) : Prop := ∃ j ∈ A, InJ Q F j ∧ g = simpleRoot j

/-- `d` becomes one of the `α_j` of the class at turn after exactly `n` rotations, the classes taken in turn: first `J ∩ A`, then `J' ∩ A`, and so on. -/
def Hit (Q : CoxFactor) (A : Set Q.B) : ℕ → F16.Refl → (Q.B →₀ ℝ) → Prop
  | 0, F, d => AJ Q F A d
  | n + 1, F, d => Hit Q A n (flip F) (cA Q F A d)

/-- 2.1. Let `j ∈ J` and `ε (α_j, y) < 0`. Then `g_j = 0` for every positive root `g` with `y ∈ Σ_g`. -/
def WBA_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (j : Q.B) (y : Q.B →₀ ℝ), InJ Q F j → epsJ F * bf Q (simpleRoot j) y < 0 →
    ∀ g, IsPosRoot Q g → ⇑y ∈ HXU06.SigmaT Q g → g j = 0

/-- 2.2 (a). `Σ_g` does not change along `ω_k` if `g_k = 0` (the frame's `omegaV k` is `2 ω_k`, so `(g, omegaV k) = g_k`). -/
def WBA_B : Prop :=
  ∀ (Q : CoxFactor) (g : Q.B →₀ ℝ) (k : Q.B), IsPosRoot Q g → g k = 0 → ∀ (y : Q.B →₀ ℝ) (t : ℝ), ⇑y ∈ HXU06.SigmaT Q g →
    ⇑(y + t • omegaV Q k) ∈ HXU06.SigmaT Q g

/-- The generic points of `Σ_x` are dense in `Σ_x`: points of `Σ_x` that lie on the hyperplane of no other positive root. -/
def WBA_C : Prop :=
  ∀ (Q : CoxFactor) (x v : Q.B →₀ ℝ), IsPosRoot Q x → ⇑v ∈ HXU06.SigmaT Q x → ∀ U ∈ nhds ⇑v,
    ∃ v' : Q.B →₀ ℝ, ⇑v' ∈ U ∧ ⇑v' ∈ HXU06.SigmaT Q x ∧ ∀ g, IsPosRoot Q g → bf Q g v' = 0 → g = x

/-- `Σ_g` lies in the hyperplane of `g`; for a simple root it is the whole hyperplane. -/
def WBA_D : Prop :=
  ∀ (Q : CoxFactor), (∀ g y : Q.B →₀ ℝ, IsPosRoot Q g → ⇑y ∈ HXU06.SigmaT Q g → bf Q g y = 0) ∧
    ∀ (i : Q.B) (y : Q.B →₀ ℝ), bf Q (simpleRoot i) y = 0 → ⇑y ∈ HXU06.SigmaT Q (simpleRoot i)

/-- 0.3, first part: if `x` is near `v` and `x ∈ Σ_g`, then `v ∈ Σ_g`. -/
def WBA_E : Prop :=
  ∀ (Q : CoxFactor) (v : Q.B →₀ ℝ), ∀ᶠ x in nhds ⇑v, ∀ g, IsPosRoot Q g → x ∈ HXU06.SigmaT Q g → ⇑v ∈ HXU06.SigmaT Q g

/-- 0.3, second part: let `v ∈ Σ_d`, and let `d` be no combination with two positive coefficients of two different positive roots whose walls contain `v`. Then all `x` near `v` with
`(d, x) = 0` are in `Σ_d`. -/
def WBA_F : Prop :=
  ∀ (Q : CoxFactor) (d v : Q.B →₀ ℝ), IsPosRoot Q d → ⇑v ∈ HXU06.SigmaT Q d →
    (∀ p p', IsPosRoot Q p → IsPosRoot Q p' → ⇑v ∈ HXU06.SigmaT Q p → ⇑v ∈ HXU06.SigmaT Q p' → p ≠ p' →
      ∀ a b : ℝ, 0 < a → 0 < b → d ≠ a • p + b • p') →
        ∀ᶠ x in nhds ⇑v, HXU06.rootForm Q d x = 0 → x ∈ HXU06.SigmaT Q d

/-- Everything on the walls. -/
def WBA_ALL : Prop := WBA_A ∧ WBA_B ∧ WBA_C ∧ WBA_D ∧ WBA_E ∧ WBA_F

/-- The component `Y` is open, convex, nonempty; it is the component of each of its points. A point of the closure of `Y` that lies in no `Σ_g`, `g ∈ N(q)`, is in `Y`. -/
def SGN_A : Prop :=
  ∀ (Q : CoxFactor) (q v0 : Q.B →₀ ℝ), Out Q q v0 →
    IsOpen (Yf Q q v0) ∧ Convex ℝ (Yf Q q v0) ∧ v0 ∈ SNV.Yc Q q v0 ∧
    (∀ y ∈ SNV.Yc Q q v0, Out Q q y ∧ Yf Q q y = Yf Q q v0) ∧
    ∀ v, InCl Q q v0 v → Out Q q v → v ∈ SNV.Yc Q q v0

/-- 0.6. Let `N(q)` be supported on `A`, `d ∈ N(q)`, `v` in the closure of `Y`, `Ro_A(v) = {d}`. Then `(d, .)` has one strict sign `s` on `Y`, all points near `v` on this side are in
`Y`, and the points near `v` with `(d, .) = 0` are in the closure of `Y` and in `Σ_d`. -/
def SGN_B : Prop :=
  ∀ (Q : CoxFactor) (A : Set Q.B) (q v0 : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 → ∀ d ∈ HXU06.Nq Q q, ∀ v, InCl Q q v0 v → Ro Q A v = {d} →
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ y ∈ SNV.Yc Q q v0, 0 < s * bf Q d y) ∧
      (∀ᶠ x in nhds ⇑v, 0 < s * HXU06.rootForm Q d x → x ∈ Yf Q q v0) ∧
      ∀ᶠ x in nhds ⇑v, HXU06.rootForm Q d x = 0 → x ∈ closure (Yf Q q v0) ∧ x ∈ HXU06.SigmaT Q d

/-- Let `y ∈ Y` and change `y` along some `ω_j`, `j ∈ J`, such that `ε (α_j, .) < 0` at the beginning and at the end for each of these `j`. Then the new point is in `Y`. -/
def SGN_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ), Out Q q v0 → ∀ y ∈ SNV.Yc Q q v0, ∀ s : Q.B → ℝ,
    (∀ j, s j ≠ 0 → InJ Q F j ∧ epsJ F * bf Q (simpleRoot j) y < 0 ∧ epsJ F * (bf Q (simpleRoot j) y + s j) < 0) →
      y + ∑ j, s j • omegaV Q j ∈ SNV.Yc Q q v0

/-- Let `j ∈ J`, and let `Y` have a point with `ε (α_j, .) < 0`. Then `d_j = 0` for every positive root `d` with `ε (d, .) > 0` on `Y`. -/
def SGN_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ), Out Q q v0 → ∀ j, InJ Q F j →
    (∃ y ∈ SNV.Yc Q q v0, epsJ F * bf Q (simpleRoot j) y < 0) →
      ∀ d, IsPosRoot Q d → (∀ y ∈ SNV.Yc Q q v0, 0 < epsJ F * bf Q d y) → d j = 0

/-- Everything on one component. -/
def SGN_ALL : Prop := SGN_A ∧ SGN_B ∧ SGN_C ∧ SGN_D

/-- 2.3, MOVING A FACET. `N(q)` supported on `A`, `d ∈ N+_A(Y)`, and for every `j ∈ J ∩ A` with `α_j ≠ d` the component `Y` has a point with `ε (α_j, .) > 0`. Then the closure
of `Y` has ONE point `v` with `Ro_A(v) = {d}` and `ε (α_j, v) > 0` for all `j ∈ J ∩ A` with `α_j ≠ d`. -/
def HMV_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (q v0 : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 → ∀ d ∈ NP Q F A q v0,
    (∀ j ∈ A, InJ Q F j → simpleRoot j ≠ d → ∃ y ∈ SNV.Yc Q q v0, 0 < epsJ F * bf Q (simpleRoot j) y) →
      ∃ v, InCl Q q v0 v ∧ Ro Q A v = {d} ∧ ∀ j ∈ A, InJ Q F j → simpleRoot j ≠ d → 0 < epsJ F * bf Q (simpleRoot j) v

/-- The two classes and the rotation `c = c_(J ∩ A)`: exchange of the arguments of the form, support, `c c = 1`, `c` keeps `( , )`, and `c` maps a positive root supported on `A` that is no
`α_j`, `j ∈ J ∩ A`, to such a root. -/
def ROT_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B),
    epsJ (flip F) = -epsJ F ∧ (∀ i, InJ Q (flip F) i ↔ ¬ InJ Q F i) ∧ (∀ x y, DIMC.EF Q (flip F) x y = DIMC.EF Q F y x) ∧
    (∀ x y, Supp Q A x → Supp Q A y → DIMC.EF Q F (cA Q F A x) (cA Q F A y) = DIMC.EF Q F y x) ∧
    (∀ x, Supp Q A x → Supp Q A (cA Q F A x)) ∧ (∀ x, cA Q F A (cA Q F A x) = x) ∧ (∀ x y, bf Q (cA Q F A x) (cA Q F A y) = bf Q x y) ∧
    ∀ g, IsPosRoot Q g → Supp Q A g → ¬ AJ Q F A g → IsPosRoot Q (cA Q F A g) ∧ ¬ AJ Q F A (cA Q F A g)

/-- 3.1. Let `ε (α_j, y) ≥ 0` for `j ∈ J ∩ A`, `g` a positive root supported on `A`, no `α_j`, `j ∈ J ∩ A`, and `y ∈ Σ_g`. Then `-c y ∈ Σ_(c g)`, `c = c_(J ∩ A)`. -/
def ROT_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (y g : Q.B →₀ ℝ), (∀ j ∈ A, InJ Q F j → 0 ≤ epsJ F * bf Q (simpleRoot j) y) →
    IsPosRoot Q g → Supp Q A g → ¬ AJ Q F A g → ⇑y ∈ HXU06.SigmaT Q g → ⇑(-cA Q F A y) ∈ HXU06.SigmaT Q (cA Q F A g)

/-- ROTATION OF A COMPONENT. Let `N(q)` be supported on `A`, and let `y0 ∈ Y` have `ε (α_j, y0) > 0` for all `j ∈ J ∩ A`; `c = c_(J ∩ A)`, `v1 = -c y0`. There is a vector `q1` with `N(q1)`
supported on `A` and `(g, q1) = (c g, q)` for all roots `g` supported on `A`, such that `v1 ∉ O(q1)`, and for the component `Y1` of `v1`: (1) `-c` maps every `y ∈ Y` with `ε (α_j, y) > 0` on
`J ∩ A` into `Y1`; (2) (3) a root of `N+_A(Y)` (of `N-_A(Y)`) that has a point `v` in the closure of `Y` with `Ro_A(v) = {d}` and `ε (α_j, v) > 0` on `J ∩ A` goes by `c` to a root of
`N+_A(Y1)` (of `N-_A(Y1)`) for the OTHER class; (4) a root of `P_A(Y)` that is no `α_j`, `j ∈ J ∩ A`, and has a point `v ∈ Y ∩ Σ_x` with `ε (α_j, v) > 0` on `J ∩ A` goes by `c` to a root of `P_A(Y1)`. -/
def ROT_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (q v0 : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 →
    ∀ y0 ∈ SNV.Yc Q q v0, (∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) y0) →
      ∃ q1, NSupp Q A q1 ∧ (∀ g ∈ roots Q.cs, Supp Q A g → bf Q g q1 = bf Q (cA Q F A g) q) ∧ Out Q q1 (-cA Q F A y0) ∧
        (∀ y ∈ SNV.Yc Q q v0, (∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) y) → -cA Q F A y ∈ SNV.Yc Q q1 (-cA Q F A y0)) ∧
        (∀ d ∈ NP Q F A q v0, (∃ v, InCl Q q v0 v ∧ Ro Q A v = {d} ∧ ∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) v) →
          cA Q F A d ∈ NP Q (flip F) A q1 (-cA Q F A y0)) ∧
        (∀ d ∈ NM Q F A q v0, (∃ v, InCl Q q v0 v ∧ Ro Q A v = {d} ∧ ∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) v) →
          cA Q F A d ∈ NM Q (flip F) A q1 (-cA Q F A y0)) ∧
        ∀ x ∈ PY Q A q v0, ¬ AJ Q F A x →
          (∃ v ∈ SNV.Yc Q q v0, ⇑v ∈ HXU06.SigmaT Q x ∧ ∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) v) →
            cA Q F A x ∈ PY Q A q1 (-cA Q F A y0)

/-- DROPPING A NODE. For every `q` and every node `j` there is `q'` with `N(q') = {g ∈ N(q) : g_j = 0}`. If `N(q)` is supported on `A` and `Y'` is the component of `v0` for such a `q'`, then the
roots of `N+_A(Y)`, `N-_A(Y)`, `P_A(Y)` with `j`-coefficient `0` are in `N+_(A-j)(Y')`, `N-_(A-j)(Y')`, `P_(A-j)(Y')`. -/
def DRP_A : Prop :=
  ∀ (Q : CoxFactor) (j : Q.B) (q : Q.B →₀ ℝ), ∃ q', (∀ g, g ∈ HXU06.Nq Q q' ↔ g ∈ HXU06.Nq Q q ∧ g j = 0) ∧
    ∀ (F : F16.Refl) (A : Set Q.B) (v0 : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 →
      NSupp Q (A \ {j}) q' ∧ Out Q q' v0 ∧
      (∀ d ∈ NP Q F A q v0, d j = 0 → d ∈ NP Q F (A \ {j}) q' v0) ∧
      (∀ d ∈ NM Q F A q v0, d j = 0 → d ∈ NM Q F (A \ {j}) q' v0) ∧
      ∀ x ∈ PY Q A q v0, x j = 0 → x ∈ PY Q (A \ {j}) q' v0

/-- TERMINATION. Rotate a positive root supported on `A` by `c_(J ∩ A)`, `c_(J' ∩ A)`, ... in turn: it becomes one of the `α_j` of the class at turn. -/
def TRM_A : Prop := ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (d : Q.B →₀ ℝ), IsPosRoot Q d → Supp Q A d → ∃ n, Hit Q A n F d

/-- LEMMA H. `N(q)` supported on `A`, `Y` a component, `d ∈ N+_A(Y)`, `x ∈ N-_A(Y)` or `x ∈ P_A(Y)`: `⟨d, x⟩ ≤ 0`. Both classes `J`. -/
def HHS_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (q v0 : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 →
    ∀ d ∈ NP Q F A q v0, ∀ x ∈ NM Q F A q v0 ∪ PY Q A q v0, DIMC.EF Q F d x ≤ 0

/-- LEMMA E. `N(q)` supported on `A`, `Y` a component, `d ∈ N+_A(Y)`, `g ∈ N-_A(Y)`: `⟨d, g⟩ = 0`. -/
def HEQ_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B) (q v0 : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 →
    ∀ d ∈ NP Q F A q v0, ∀ g ∈ NM Q F A q v0, DIMC.EF Q F d g = 0

/-- `N+(Y)` and `N-(Y)`, the FACETS of `Y` (all nodes). -/
def FP (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) := NP Q F Set.univ q v0

/-- See `FP`. -/
def FM (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) := NM Q F Set.univ q v0

/-- (0.6): `Y` is cut out by its facets. -/
def FCT_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ), Out Q q v0 →
    ∀ y, y ∈ SNV.Yc Q q v0 ↔ (∀ d ∈ FP Q F q v0, 0 < epsJ F * bf Q d y) ∧ ∀ d ∈ FM Q F q v0, epsJ F * bf Q d y < 0

/-- If `x` is a facet of `Y`, `w` in the closure of `Y` and `(x, w) = 0`, then `w ∈ Σ_x`. -/
def FCT_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ), Out Q q v0 → ∀ x ∈ FP Q F q v0 ∪ FM Q F q v0, ∀ w, InCl Q q v0 w → bf Q x w = 0 →
    ⇑w ∈ HXU06.SigmaT Q x

/-- DUALITY (Gordan, with equations). `S` a finite set of vectors, `G` a finite set of vectors. If no `z` has `(s, z) > 0` for all `s ∈ S` and `(g, z) = 0` for all `g ∈ G`, then a combination of `S` with
coefficients `≥ 0`, not all `0`, lies in the span of `G`. -/
def GOR_A : Prop :=
  ∀ (Q : CoxFactor) (S G : Finset (Q.B →₀ ℝ)), (¬ ∃ z, (∀ s ∈ S, 0 < bf Q s z) ∧ ∀ g ∈ G, bf Q g z = 0) →
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ s ∈ S, 0 ≤ c s) ∧ (∃ s ∈ S, 0 < c s) ∧ ∑ s ∈ S, c s • s ∈ Submodule.span ℝ (↑G : Set (Q.B →₀ ℝ))

/-- `q2` is a small change of `q` to the negative side: `N(q2) = N(q) ∪ Φ_G⁺`. -/
def Per (Q : CoxFactor) (q q2 : Q.B →₀ ℝ) : Prop := ∀ g, g ∈ HXU06.Nq Q q2 ↔ g ∈ HXU06.Nq Q q ∨ (g ∈ RSD.PhiG Q q ∧ IsPosRoot Q g)

/-- `G-(R)`: the facets of the piece `R` (the component of `r0` for `q2`) on the negative side that are in `Φ_G`. -/
def GM (Q : CoxFactor) (F : F16.Refl) (q q2 r0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) := FM Q F q2 r0 ∩ RSD.PhiG Q q

/-- `G+(R)`: the same on the positive side. -/
def GP (Q : CoxFactor) (F : F16.Refl) (q q2 r0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) := FP Q F q2 r0 ∩ RSD.PhiG Q q

/-- There is a small change `q2` of `q`. Every piece `R` that meets `Y` is inside `Y`; a facet of `R` in `N(q)` is a facet of `Y` on the same side; a facet of `R` in `Φ_G` is the root of a wall that meets `Y`. -/
def VRA_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), (∃ q2, Per Q q q2) ∧
    ∀ q2, Per Q q q2 → ∀ r0, Out Q q2 r0 → Out Q q r0 ∧ SNV.Yc Q q2 r0 ⊆ SNV.Yc Q q r0 ∧
      (∀ d ∈ FP Q F q2 r0, d ∈ HXU06.Nq Q q → d ∈ FP Q F q r0) ∧ (∀ d ∈ FM Q F q2 r0, d ∈ HXU06.Nq Q q → d ∈ FM Q F q r0) ∧
      ∀ g ∈ FP Q F q2 r0 ∪ FM Q F q2 r0, g ∈ RSD.PhiG Q q → g ∈ PY Q Set.univ q r0

/-- 1.2 and 1.3. Every piece `R` has a point `z` in its closure and in `Y` with `(g, z) = 0` on `G-(R)`, `ε (g, z) > 0` on `G+(R)`. -/
def VRA_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q q2 r0 : Q.B →₀ ℝ), Per Q q q2 → Out Q q2 r0 →
    ∃ z, InCl Q q2 r0 z ∧ z ∈ SNV.Yc Q q r0 ∧ (∀ g ∈ GM Q F q q2 r0, bf Q g z = 0) ∧ ∀ g ∈ GP Q F q q2 r0, 0 < epsJ F * bf Q g z

/-- 1.4. If `G+(R)` is not empty, there is `w ∈ Y` in the closure of `R` with `(g, w) = 0` on `G-(R)` and `(g0, w) = 0` for one `g0 ∈ G+(R)`. -/
def VRA_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q q2 r0 : Q.B →₀ ℝ), Per Q q q2 → Out Q q2 r0 → (GP Q F q q2 r0).Nonempty →
    ∃ w, InCl Q q2 r0 w ∧ w ∈ SNV.Yc Q q r0 ∧ (∀ g ∈ GM Q F q q2 r0, bf Q g w = 0) ∧ ∃ g0 ∈ GP Q F q q2 r0, bf Q g0 w = 0

/-- 2.1. For every `w ∈ Y` there is a piece `R(w)` inside `Y` such that all positive roots `g` of `Φ_G` with `w ∈ Σ_g` are in the span of `G-(R(w))`. -/
def VCL_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q q2 y0 : Q.B →₀ ℝ), Per Q q q2 → Out Q q y0 → ∀ w ∈ SNV.Yc Q q y0,
    ∃ r ∈ SNV.Yc Q q y0, Out Q q2 r ∧ ∀ g ∈ RSD.PhiG Q q, IsPosRoot Q g → ⇑w ∈ HXU06.SigmaT Q g → g ∈ Submodule.span ℝ (GM Q F q q2 r)

/-- 2.4. For every piece `R` inside `Y` there is a piece `R*` inside `Y` with `G+(R*)` empty and `span G-(R)` inside `span G-(R*)`. -/
def VCL_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q q2 y0 : Q.B →₀ ℝ), Per Q q q2 → Out Q q y0 → ∀ r ∈ SNV.Yc Q q y0, Out Q q2 r →
    ∃ r' ∈ SNV.Yc Q q y0, Out Q q2 r' ∧ GP Q F q q2 r' = ∅ ∧ Submodule.span ℝ (GM Q F q q2 r) ≤ Submodule.span ℝ (GM Q F q q2 r')

/-- 3. Any two pieces inside `Y` with `G+` empty are the same. -/
def VEN_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q q2 y0 : Q.B →₀ ℝ), Per Q q q2 → Out Q q y0 → ∀ r ∈ SNV.Yc Q q y0, ∀ r' ∈ SNV.Yc Q q y0, Out Q q2 r → Out Q q2 r' →
    GP Q F q q2 r = ∅ → GP Q F q q2 r' = ∅ → SNV.Yc Q q2 r = SNV.Yc Q q2 r'

/-- VSTAR at every factor and every vector `q` (dominant or not). -/
def VEN_B : Prop := ∀ (Q : CoxFactor) (q : Q.B →₀ ℝ), VST.VstarQ Q q

end HRT

namespace WBA

def UNIT_WBA : Prop := HXU06.CF91 → DEFM.DEFM_A → DEFM.DEFM_D → HRT.WBA_ALL

end WBA

namespace HXWBAAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06 WAL

open Filter

open scoped BigOperators Topology

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)

lemma carrier (v : V) : ∃ (S : Finset V) (t : V → ℝ),
    S ∈ gammaC Q.chi ∧ (∀ a ∈ S, 0 < t a) ∧ pt Q S t = ⇑v := by
  classical
  obtain ⟨x,hx⟩ := (U06dAux.lamE Q).surjective v
  obtain ⟨S,⟨hS,t,ht,he⟩,_⟩ := U22tAux.rootFanCarriers3 Q x
  refine ⟨S,t,hS,ht,?_⟩
  have eqn := congrArg (U06dAux.lamE Q) he
  rw [map_sum] at eqn
  simp only [map_smul] at eqn
  exact congrArg DFunLike.coe (eqn.trans hx)

lemma signed_simple (F : F16.Refl) {j : Q.B} (hj : InJ Q F j) (a : V) :
    epsJ F * bf Q (simpleRoot j) (lam Q a) = a j / 2 := by
  have h := U06sAux.lam_pair_simple Q a j
  change 2 * bf Q (simpleRoot j) (lam Q a) = (if Q.chi.colour j then _ else _) at h
  cases F <;> simp only [InJ] at hj <;> simp [hj, epsJ] at h ⊢ <;> linarith

lemma simple_coordinate : WBA_A := by
  classical
  intro Q F j y hj hy g _ hg
  obtain ⟨S,t,hS,ht,hpt⟩ := carrier Q y
  have hp := HXWALAux.perp_of_pt_sigma Q (g := g) hS ht (by rwa [hpt])
  have hn : -simpleRoot j ∈ S := by
    by_contra h
    have nonneg : 0 ≤ epsJ F * rootForm Q (simpleRoot j) (pt Q S t) := by
      rw [HXWALAux.signed_pt]
      apply Finset.sum_nonneg
      intro a ha
      rw [signed_simple Q F hj]
      apply mul_nonneg (ht _ ha).le
      apply div_nonneg _ (by norm_num)
      rcases (F16.mem_aPos Q.cs a).1 (((CpfApi.mem_gammaC_iff Q.chi S).1 hS).1 ha) with pa | ⟨i,hi⟩
      · exact pa.2 j
      · subst a
        have hji : j ≠ i := by rintro rfl; exact h ha
        simp [simpleRoot,hji]
    rw [hpt,HXREAAux.eval_coe] at nonneg
    exact hy.not_ge nonneg
  have hz := hp _ hn
  rw [U06sAux.lam_neg,HXSLCAux.lam_simple] at hz
  change (gf Q g) (-((HXSLCAux.weightSign (Q.chi.colour j) / 2) • omegaV Q j)) = 0 at hz
  rw [map_neg,map_smul,smul_eq_mul] at hz
  have hω : gf Q g (omegaV Q j) = g j := U09b2Aux.omega_pair Q j g
  rw [hω] at hz
  cases hcol : Q.chi.colour j <;> simp [hcol,HXSLCAux.weightSign] at hz <;> linarith

lemma coord_zero_of_split {g p q : V} {a b : ℝ} (hp : IsPosRoot Q p) (hq : IsPosRoot Q q)
    (ha : 0 < a) (hb : 0 < b) (he : g = a • p + b • q) (k : Q.B) (hk : g k = 0) :
    p k = 0 ∧ q k = 0 := by
  rw [he,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at hk
  have h1 := mul_nonneg ha.le (hp.2 k)
  have h2 := mul_nonneg hb.le (hq.2 k)
  exact ⟨(mul_eq_zero.mp (show a * p k = 0 by linarith)).resolve_left ha.ne',
    (mul_eq_zero.mp (show b * q k = 0 by linarith)).resolve_left hb.ne'⟩

lemma omega_shift (wa : WAL_A) : WBA_B := by
  intro Q g k hg hk y t hy
  rw [(wa Q .S g hg).1] at hy ⊢
  have shift (r : Q.B →₀ ℝ) (hr : r k = 0) :
      rootForm Q r (⇑(y + t • omegaV Q k)) = rootForm Q r ⇑y := by
    rw [HXREAAux.eval_coe,HXREAAux.eval_coe]
    change gf Q r (y + t • omegaV Q k) = gf Q r y
    rw [map_add,map_smul,smul_eq_mul,show gf Q r (omegaV Q k) = r k from U09b2Aux.omega_pair Q k r,hr]
    ring
  refine ⟨(shift g hk).trans hy.1,fun p q hpq => ?_⟩
  obtain ⟨a,b,ha,hb,he⟩ := hpq.2.1
  rw [shift p (coord_zero_of_split Q hpq.1.1 hpq.1.2.1 ha hb he k hk).1]
  exact hy.2 p q hpq

lemma simple_hyperplane (wa : WAL_A) : WBA_D := by
  intro Q
  constructor
  · intro g y hg hy
    rw [(wa Q .S g hg).1] at hy
    exact (HXREAAux.eval_coe Q g y).symm.trans hy.1
  intro i y hy
  rw [(wa Q .S (simpleRoot i) (U09pAux.simple_positive Q i)).1]
  refine ⟨(HXREAAux.eval_coe Q _ _).trans hy,fun p q hpq => False.elim ?_⟩
  obtain ⟨a,b,ha,hb,he⟩ := hpq.2.1
  have supp (k : Q.B) (hk : k ≠ i) := coord_zero_of_split Q hpq.1.1 hpq.1.2.1 ha hb he k
    (by simp [simpleRoot,hk])
  have ep := F8.Inv.eq_simpleRoot_of_support Q.cs hpq.1.1.1 hpq.1.1.2 i (fun k hk => (supp k hk).1)
  have eq' := F8.Inv.eq_simpleRoot_of_support Q.cs hpq.1.2.1.1 hpq.1.2.1.2 i (fun k hk => (supp k hk).2)
  exact hpq.1.2.2.1 (ep.trans eq'.symm)

lemma walls_near : WBA_E := by
  intro Q v
  let N : Set (Q.B →₀ ℝ) := {g | ⇑v ∉ SigmaT Q g}
  have hv : ⇑v ∉ ZN Q N := by rintro ⟨g,hg,hy⟩; exact hg hy
  filter_upwards [(HXCVXAux.zn_closed Q N).isOpen_compl.mem_nhds hv] with x hx
  intro g _ hg
  by_contra h
  exact hx ⟨g,h,hg⟩

lemma basic_local (wa : WAL_A) (wb : WAL_B) : WBA_F := by
  intro Q d v hd hv hbasic
  obtain ⟨S,t,hS,ht,hpt⟩ := carrier Q v
  have hp := HXWALAux.perp_of_pt_sigma Q (g := d) hS ht (by rwa [hpt])
  have mem (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) (hper : Perp Q S r) : ⇑v ∈ SigmaT Q r := by
    rw [← hpt,(wa Q .S r hr).1]
    exact ((wa Q .S r hr).2 S hS t ht).1 hper
  have loc := (wb Q .S d hd S hS t ht hp).2.2 (fun p q hp hq h1 h2 a b ha hb hne =>
    hbasic p q hp hq (mem p hp h1) (mem q hq h2) hne a b ha hb)
  rwa [hpt,← (wa Q .S d hd).1] at loc

lemma avoid_one (wa : WAL_A) {x g v : V} (hx : IsPosRoot Q x) (hg : IsPosRoot Q g)
    (hne : g ≠ x) (hv : ⇑v ∈ SigmaT Q x) {O : Set (Q.B → ℝ)} (hO : IsOpen O)
    (hvO : ⇑v ∈ O) : ∃ w : V, ⇑w ∈ O ∧ ⇑w ∈ SigmaT Q x ∧ bf Q g w ≠ 0 := by
  classical
  by_cases hz : bf Q g v ≠ 0
  · exact ⟨v,hvO,hv,hz⟩
  have hzero := not_ne_iff.mp hz
  obtain ⟨b,hb,hx0,hg0⟩ := HXWALAux.separating_label Q .S RSALL.slices hx hg hne
  have wall := (wa Q .S x hx).1
  rw [wall] at hv
  have hbwall : ⇑(lam Q b) ∈ Wall Q .S x := by
    refine ⟨(HXREAAux.eval_coe Q _ _).trans hx0,fun p q plane => ?_⟩
    rw [HXREAAux.eval_coe]
    exact HXWALAux.label_cut Q .S RSALL.slices hb hx0 plane
  let path := fun s : ℝ => (⇑v : Q.B → ℝ) + s • (⇑(lam Q b) : Q.B → ℝ)
  have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have ev : ∀ᶠ s in 𝓝 (0 : ℝ), path s ∈ O :=
    (hO.preimage hc).mem_nhds (by simpa [path] using hvO)
  have ev' := ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨s,hsO,hs⟩ := (ev'.and (show ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
    0 < s from self_mem_nhdsWithin)).exists
  refine ⟨v + s • lam Q b,hsO,?_,?_⟩
  · rw [wall]
    change path s ∈ Wall Q .S x
    have value (p : V) : rootForm Q p (path s) =
        rootForm Q p ⇑v + s * rootForm Q p ⇑(lam Q b) := by simp [path]
    refine ⟨by rw [value,hv.1,hbwall.1]; ring,fun p q plane => ?_⟩
    rw [value,mul_add,mul_left_comm (epsJ .S)]
    exact add_nonpos (hv.2 p q plane) (mul_nonpos_of_nonneg_of_nonpos hs.le (hbwall.2 p q plane))
  · change gf Q g (v + s • lam Q b) ≠ 0
    rw [map_add,map_smul,smul_eq_mul,show gf Q g v = 0 from hzero,zero_add]
    exact mul_ne_zero hs.ne' hg0

lemma avoid_finset (wa : WAL_A) {x : V} (hx : IsPosRoot Q x) (S : Finset V)
    (hS : ∀ g ∈ S, IsPosRoot Q g ∧ g ≠ x) (v : V) (hv : ⇑v ∈ SigmaT Q x)
    (O : Set (Q.B → ℝ)) (hO : IsOpen O) (hvO : ⇑v ∈ O) :
    ∃ w : V, ⇑w ∈ O ∧ ⇑w ∈ SigmaT Q x ∧ ∀ g ∈ S, bf Q g w ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing v O with
  | empty => exact ⟨v,hvO,hv,by simp⟩
  | @insert g S _ ih =>
    obtain ⟨hg,hne⟩ := hS g (Finset.mem_insert_self g S)
    obtain ⟨u,huO,hu,hgu⟩ := avoid_one Q wa hx hg hne hv hO hvO
    have op : IsOpen {z : Q.B → ℝ | rootForm Q g z ≠ 0} :=
      isOpen_ne_fun (rootForm Q g).continuous_of_finiteDimensional continuous_const
    obtain ⟨w,hwO,hw,good⟩ := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
      u hu _ (hO.inter op) ⟨huO,by simpa only [Set.mem_ofPred_eq,HXREAAux.eval_coe] using hgu⟩
    refine ⟨w,hwO.1,hw,fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa only [Set.mem_ofPred_eq,HXREAAux.eval_coe] using hwO.2
    · exact good r hr

lemma generic_dense (wa : WAL_A) : WBA_C := by
  classical
  intro Q x v hx hv U hU
  obtain ⟨O,hOU,hO,hvO⟩ := mem_nhds_iff.mp hU
  let S := (aPos Q.cs).filter (fun g => IsPosRoot Q g ∧ g ≠ x)
  obtain ⟨w,hwO,hw,good⟩ := avoid_finset Q wa hx S (fun _ h => (Finset.mem_filter.mp h).2)
    v hv O hO hvO
  refine ⟨w,hOU hwO,hw,fun g hg hz => ?_⟩
  by_contra hne
  exact good g (Finset.mem_filter.mpr ⟨(F16.mem_aPos Q.cs _).2 (Or.inl hg),hg,hne⟩) hz

end HXWBAAux

theorem WBA.unitProof_WBA : WBA.UNIT_WBA := by
  intro cf _ _
  obtain ⟨wa,wb⟩ := RSALL.walls cf
  exact ⟨HXWBAAux.simple_coordinate, HXWBAAux.omega_shift wa, HXWBAAux.generic_dense wa,
    HXWBAAux.simple_hyperplane wa, HXWBAAux.walls_near, HXWBAAux.basic_local wa wb⟩

namespace SGN

def UNIT_SGN : Prop := HXU06.CF91 → HRT.WBA_ALL → HRT.SGN_ALL

end SGN

namespace HXSGNAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06

open scoped Topology

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem component (cf : CF91) : SGN_A := by
  intro Q q v₀ h₀
  obtain ⟨ho, hc⟩ := RSALL.convex cf Q q (⇑v₀) h₀
  refine ⟨ho, hc, mem_connectedComponentIn h₀, ?_, ?_⟩
  · intro y hy
    exact ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm⟩
  · intro v hv hvout
    have hv' : ⇑v ∈ Yf Q q v := mem_connectedComponentIn hvout
    have hopen : IsOpen (Yf Q q v) := (RSALL.convex cf Q q (⇑v) hvout).1
    obtain ⟨x, hxv, hx₀⟩ := mem_closure_iff_nhds.mp hv _ (hopen.mem_nhds hv')
    change ⇑v ∈ Yf Q q v₀
    unfold Yf at hxv hx₀ hv' ⊢
    rwa [connectedComponentIn_eq hx₀, ← connectedComponentIn_eq hxv]

private theorem wall_sum (wb : WBA_B) (Q : CoxFactor) {g : Q.B →₀ ℝ}
    (hg : IsPosRoot Q g) (s : Q.B → ℝ) (hz : ∀ j, s j ≠ 0 → g j = 0)
    (y : Q.B →₀ ℝ) (hy : ⇑y ∈ SigmaT Q g) (T : Finset Q.B) :
    ⇑(y + ∑ j ∈ T, s j • omegaV Q j) ∈ SigmaT Q g := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hy
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj, add_comm (s j • omegaV Q j), ← add_assoc]
    by_cases h : s j = 0
    · simpa [h] using ih
    · exact wb Q g j hg (hz j h) _ _ ih

theorem move (wa : WBA_A) (wb : WBA_B) : SGN_C := by
  classical
  intro Q F q v₀ h₀ y hy s hs
  let u := ∑ j, s j • omegaV Q j
  let f : ℝ → Q.B → ℝ := fun t => ⇑y + t • ⇑u
  have hf (t : ℝ) : f t = ⇑(y + t • u) := rfl
  have hcont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let P := f '' Set.Icc (0 : ℝ) 1
  have hpath : IsPreconnected P := isPreconnected_Icc.image f hcont.continuousOn
  have hstart : ⇑y ∈ P := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩
  have hend : ⇑(y + u) ∈ P := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hf]⟩
  have hout : Out Q q y := connectedComponentIn_subset _ _ hy
  have havoid : P ⊆ (ZN Q (Nq Q q))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ⟨g, hg, hwall⟩
    have hz (j : Q.B) (hj : s j ≠ 0) : g j = 0 := by
      obtain ⟨hJ, hneg, hneg'⟩ := hs j hj
      apply wa Q F j (y + t • u) hJ _ g hg.1 (hf t ▸ hwall)
      have hpair : bf Q (simpleRoot j) u = s j := by
        change (CoxeterMatrix.geometricForm Q.M (simpleRoot j)) (∑ k, s k • omegaV Q k) = _
        simp only [map_sum, map_smul, smul_eq_mul]
        change ∑ k, s k * bf Q (simpleRoot j) (omegaV Q k) = _
        simp [U09b2Aux.omega_pair, simpleRoot, Finsupp.single_apply]
      have hval : bf Q (simpleRoot j) (y + t • u) =
          bf Q (simpleRoot j) y + t * bf Q (simpleRoot j) u := by simp [bf]
      rw [hval, hpair]
      have hn := (convex_Iio (𝕜 := ℝ) (0 : ℝ)) hneg hneg'
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      change (1 - t) * _ + t * _ < 0 at hn
      linarith only [hn]
    let b : Q.B → ℝ := fun j => -t * s j
    have hb (j) (hne : b j ≠ 0) : g j = 0 := hz j (fun he => hne (by simp [b, he]))
    have hw := wall_sum wb Q hg.1 b hb (y + t • u) (hf t ▸ hwall) Finset.univ
    have he : ∑ j, b j • omegaV Q j = (-t) • u := by simp [b, u, Finset.smul_sum, mul_smul]
    rw [he, neg_smul, add_neg_cancel_right] at hw
    exact hout ⟨g, hg, hw⟩
  have hm := hpath.subset_connectedComponentIn hstart havoid hend
  change ⇑(y + u) ∈ connectedComponentIn _ ⇑v₀
  rw [connectedComponentIn_eq hy]
  exact hm

theorem vanish (hc : SGN_C) : SGN_D := by
  classical
  intro Q F q v₀ h₀ j hJ ⟨y, hy, hneg⟩ d hd hpos
  by_contra hne
  have hj : 0 < d j := lt_of_le_of_ne (hd.2 j) (Ne.symm hne)
  let c := bf Q d y / d j
  have hcpos : 0 < epsJ F * c := by
    dsimp [c]
    rw [← mul_div_assoc]
    exact div_pos (hpos y hy) hj
  let s : Q.B → ℝ := fun k => if j = k then -c else 0
  have hs (k : Q.B) (hk : s k ≠ 0) : InJ Q F k ∧ epsJ F * bf Q (simpleRoot k) y < 0 ∧
      epsJ F * (bf Q (simpleRoot k) y + s k) < 0 := by
    by_cases he : j = k
    · subst k
      refine ⟨hJ, hneg, ?_⟩
      simp only [s, ite_eq_left rfl, mul_add, mul_neg]
      linarith
    · exact (hk (ite_eq_right he)).elim
  have hm := hc Q F q v₀ h₀ y hy s hs
  have he : (∑ k, s k • omegaV Q k) = -c • omegaV Q j := by
    simp [s, ite_smul]
  rw [he] at hm
  have hp := hpos _ hm
  have eqn : bf Q d (y + -c • omegaV Q j) = bf Q d y + -c * bf Q d (omegaV Q j) := by simp [bf]
  rw [eqn, U09b2Aux.omega_pair] at hp
  have hcancel : c * d j = bf Q d y := div_mul_cancel₀ _ hne
  rw [neg_mul, hcancel, add_neg_cancel, mul_zero] at hp
  exact (lt_irrefl _ hp)

private theorem facet_near (wd : WBA_D) (we : WBA_E) (wf : WBA_F)
    (Q : CoxFactor) (A : Set Q.B) (q d v : Q.B →₀ ℝ)
    (hs : NSupp Q A q) (hd : d ∈ Nq Q q) (hr : Ro Q A v = {d}) :
    rootForm Q d (⇑v) = 0 ∧ ∀ᶠ x in 𝓝 (⇑v : Q.B → ℝ),
      (x ∈ ZN Q (Nq Q q) → rootForm Q d x = 0) ∧
      (rootForm Q d x = 0 → x ∈ SigmaT Q d) := by
  have hrd : d ∈ Ro Q A v := by simp [hr]
  have uniq {r : Q.B →₀ ℝ} (h : r ∈ Ro Q A v) : r = d := by
    rw [hr] at h
    exact Set.mem_singleton_iff.mp h
  have form_zero {x : Q.B → ℝ} (hx : x ∈ SigmaT Q d) : rootForm Q d x = 0 := by
    obtain ⟨y, he⟩ := (U06dAux.toPi Q).surjective x
    change ⇑y = x at he
    subst x
    exact (HXREAAux.eval_coe Q d y).trans ((wd Q).1 d y hd.1 hx)
  refine ⟨form_zero hrd.2.2, ?_⟩
  have indecomp : ∀ p p', IsPosRoot Q p → IsPosRoot Q p' → ⇑v ∈ SigmaT Q p →
      ⇑v ∈ SigmaT Q p' → p ≠ p' → ∀ a b : ℝ, 0 < a → 0 < b → d ≠ a • p + b • p' := by
    intro p p' hp hp' hv hv' hne a b ha hb he
    have coords (i : Q.B) (hi : i ∉ A) : p i = 0 ∧ p' i = 0 := by
      have h := congrArg (fun z : Q.B →₀ ℝ => z i) he
      change d i = a * p i + b * p' i at h
      rw [hs d hd i hi] at h
      constructor
      · by_contra hn
        have hpos := mul_pos ha (lt_of_le_of_ne (hp.2 i) (Ne.symm hn))
        linarith [mul_nonneg hb.le (hp'.2 i)]
      · by_contra hn
        have hpos := mul_pos hb (lt_of_le_of_ne (hp'.2 i) (Ne.symm hn))
        linarith [mul_nonneg ha.le (hp.2 i)]
    exact hne ((uniq (r := p) ⟨hp, fun i hi => (coords i hi).1, hv⟩).trans
      (uniq (r := p') ⟨hp', fun i hi => (coords i hi).2, hv'⟩).symm)
  filter_upwards [we Q v, wf Q d v hd.1 hrd.2.2 indecomp] with x hx hx'
  refine ⟨?_, hx'⟩
  rintro ⟨g, hg, hwall⟩
  have eg := uniq (r := g) ⟨hg.1, hs g hg, hx g hg.1 hwall⟩
  exact form_zero (eg ▸ hwall)

private theorem facet_geometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O W : Set E) (v₀ v : E) (L : E →ₗ[ℝ] ℝ) (hL : Continuous L)
    (h₀ : v₀ ∈ Oᶜ) (hopen : IsOpen (connectedComponentIn Oᶜ v₀))
    (hc : Convex ℝ (connectedComponentIn Oᶜ v₀))
    (hv : v ∈ closure (connectedComponentIn Oᶜ v₀)) (hzv : L v = 0) (hw : W ⊆ O)
    (hnear : ∀ᶠ x in 𝓝 v, (x ∈ O → L x = 0) ∧ (L x = 0 → x ∈ W)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ z ∈ connectedComponentIn Oᶜ v₀, 0 < s * L z) ∧
      (∀ᶠ x in 𝓝 v, 0 < s * L x → x ∈ connectedComponentIn Oᶜ v₀) ∧
      ∀ᶠ x in 𝓝 v, L x = 0 → x ∈ closure (connectedComponentIn Oᶜ v₀) ∧ x ∈ W := by
  let Y := connectedComponentIn Oᶜ v₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let B := Metric.ball v r
  have hB : B ∈ 𝓝 v := Metric.ball_mem_nhds _ hr
  have hcv : Convex ℝ B := convex_ball _ _
  have hzero (z : E) (hz : z ∈ Y) : L z ≠ 0 := by
    intro hzz
    have hvseg : v ∈ closure (openSegment ℝ v z) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ v z)
    obtain ⟨x, hxB, hseg⟩ := mem_closure_iff_nhds.mp hvseg _ hB
    have hzint : z ∈ interior Y := by rwa [show interior Y = Y from hopen.interior_eq]
    have hxY := interior_subset (hc.openSegment_closure_interior_subset_interior hv hzint hseg)
    obtain ⟨a, b, _, _, _, rfl⟩ := hseg
    have hxzero : L (a • v + b • z) = 0 := by simp [hzv, hzz]
    exact (connectedComponentIn_subset _ _ hxY) (hw ((hball hxB).2 hxzero))
  have hbase : v₀ ∈ Y := mem_connectedComponentIn h₀
  have barred (z z' : E) (hz : z ∈ Y) (hz' : z' ∈ Y) (hn : L z ≤ 0) (hp : 0 ≤ L z') : False := by
    obtain ⟨x, hx, h⟩ := hc.isPreconnected.intermediate_value hz hz' hL.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (L z) (L z') from ⟨hn, hp⟩)
    exact hzero x hx h
  obtain ⟨s, hsign, hall⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ Y, 0 < s * L z := by
    rcases lt_or_gt_of_ne (hzero v₀ hbase) with hn | hp
    · refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
      have : L z < 0 := lt_of_not_ge fun h => barred v₀ z hbase hz hn.le h
      linarith
    · refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
      have : 0 < L z := lt_of_not_ge fun h => barred z v₀ hz hbase h hp.le
      simpa using this
  let H := B ∩ {x : E | 0 < s * L x}
  have hconv : Convex ℝ H :=
    hcv.inter ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage (s • L))
  obtain ⟨w, hwB, hwY⟩ := mem_closure_iff_nhds.mp hv _ hB
  have hwH : w ∈ H := ⟨hwB, hall w hwY⟩
  have hsub : H ⊆ Oᶜ := by
    intro x hx hxO
    have hm : 0 < s * L x := hx.2
    rw [(hball hx.1).1 hxO, mul_zero] at hm
    exact lt_irrefl _ hm
  have hY : H ⊆ Y := by
    change H ⊆ connectedComponentIn Oᶜ v₀
    rw [connectedComponentIn_eq hwY]
    exact hconv.isPreconnected.subset_connectedComponentIn hwH hsub
  refine ⟨s, hsign, hall, ?_, ?_⟩
  · filter_upwards [hB] with x hx using fun hp => hY ⟨hx, hp⟩
  · filter_upwards [hB] with x hx
    intro hx0
    refine ⟨?_, (hball hx).2 hx0⟩
    refine closure_mono (s := openSegment ℝ x w) ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ x w))
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    apply hY
    refine ⟨hcv hx hwB ha.le hb.le hab, ?_⟩
    change 0 < s * L (a • x + b • w)
    simp only [map_add, map_smul, smul_eq_mul, hx0, mul_zero, zero_add]
    nlinarith only [mul_pos hb (hall w hwY)]

theorem facet (sa : SGN_A) (wd : WBA_D) (we : WBA_E) (wf : WBA_F) : SGN_B := by
  intro Q A q v₀ hs h₀ d hd v hv hr
  obtain ⟨hz, hnear⟩ := facet_near wd we wf Q A q d v hs hd hr
  obtain ⟨ho, hc, _⟩ := sa Q q v₀ h₀
  obtain ⟨s, hsign, hall, hside, hface⟩ := facet_geometry (ZN Q (Nq Q q)) (SigmaT Q d)
    (⇑v₀) (⇑v) (rootForm Q d) (rootForm Q d).continuous_of_finiteDimensional
    h₀ ho hc hv hz (fun _ hx => ⟨d, hd, hx⟩) hnear
  exact ⟨s, hsign, fun y hy => by simpa only [HXREAAux.eval_coe] using hall (⇑y) hy, hside, hface⟩

end HXSGNAux

theorem SGN.unitProof_SGN : SGN.UNIT_SGN := by
  intro cf walls
  obtain ⟨wa, wb, _, wd, we, wf⟩ := walls
  have a := HXSGNAux.component cf
  have c := HXSGNAux.move wa wb
  exact ⟨a, HXSGNAux.facet a wd we wf, c, HXSGNAux.vanish c⟩

namespace HMV

def UNIT_HMV : Prop := HRT.WBA_ALL → HRT.SGN_ALL → HRT.HMV_A

end HMV

namespace HXHMVAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06 Filter Set

open scoped Topology

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : Refl)

noncomputable abbrev vec (x : Q.B → ℝ) : Q.B →₀ ℝ :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm x

@[simp] theorem coe_vec (x : Q.B → ℝ) : ⇑(vec Q x) = x :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).apply_symm_apply x

noncomputable def L (g : Q.B →₀ ℝ) : (Q.B → ℝ) →ₗ[ℝ] ℝ :=
  epsJ F • rootForm Q g

theorem L_coe (g v : Q.B →₀ ℝ) : L Q F g ⇑v = epsJ F * bf Q g v := by
  change epsJ F * rootForm Q g ⇑v = _
  rw [HXREAAux.eval_coe]

noncomputable def om (j : Q.B) : Q.B → ℝ := epsJ F • ⇑(omegaV Q j)

@[simp] theorem L_om (g : Q.B →₀ ℝ) (j : Q.B) : L Q F g (om Q F j) = g j := by
  unfold om
  rw [map_smul, L_coe, U09b2Aux.omega_pair, smul_eq_mul]
  cases F <;> simp [epsJ]

theorem L_simple_om (i j : Q.B) :
    L Q F (simpleRoot i) (om Q F j) = if i = j then 1 else 0 := by
  classical
  rw [L_om]
  by_cases h : i = j <;> simp [simpleRoot,h]

theorem wall_zero (wd : WBA_D) {g : Q.B →₀ ℝ} {x : Q.B → ℝ}
    (hg : IsPosRoot Q g) (hx : x ∈ SigmaT Q g) : L Q F g x = 0 := by
  have h := (wd Q).1 g (vec Q x) hg (by simpa using hx)
  simpa only [coe_vec] using
    (show L Q F g ⇑(vec Q x) = 0 by rw [L_coe,h,mul_zero])

theorem wall_shift (wb : WBA_B) {g : Q.B →₀ ℝ} {j : Q.B}
    (hg : IsPosRoot Q g) (hz : g j = 0) {x : Q.B → ℝ}
    (hx : x ∈ SigmaT Q g) (t : ℝ) : x + t • om Q F j ∈ SigmaT Q g := by
  have h := wb Q g j hg hz (vec Q x) (t * epsJ F) (by simpa using hx)
  simpa only [Finsupp.coe_add, Finsupp.coe_smul, coe_vec, om, smul_smul] using h

theorem component_shift (sc : SGN_C) {q v0 : Q.B →₀ ℝ} (hout : Out Q q v0)
    {j : Q.B} (hj : InJ Q F j) {x : Q.B → ℝ} (hx : x ∈ Yf Q q v0)
    {t : ℝ} (hneg : L Q F (simpleRoot j) x < 0)
    (hend : L Q F (simpleRoot j) x + t < 0) :
    x + t • om Q F j ∈ Yf Q q v0 := by
  classical
  let y := vec Q x
  have ey : ⇑y = x := coe_vec Q x
  have hy : y ∈ SNV.Yc Q q v0 := by change ⇑y ∈ Yf Q q v0; rwa [ey]
  let s : Q.B → ℝ := fun i => if i = j then t * epsJ F else 0
  have hn := sc Q F q v0 hout y hy s (by
    intro i hi
    by_cases hij : i = j
    · subst i
      rw [← ey, L_coe] at hneg hend
      refine ⟨hj,hneg,?_⟩
      simp only [s, ite_eq_left rfl, mul_add]
      cases F <;> simp [epsJ] at hend ⊢ <;> linarith
    · exact (hi (by simp [s,hij])).elim)
  have es : (∑ i, s i • omegaV Q i) = (t * epsJ F) • omegaV Q j := by
    simp [s,ite_smul]
  change ⇑(y + ∑ i, s i • omegaV Q i) ∈ Yf Q q v0 at hn
  simpa only [es, Finsupp.coe_add, Finsupp.coe_smul, ey, om, smul_smul] using hn

theorem small_positive {P : ℝ → Prop} (h : ∀ᶠ t in nhds 0, P t) :
    ∃ t, 0 < t ∧ P t := by
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t := h.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and hh).exists

theorem line_near (x u : Q.B → ℝ) {P : (Q.B → ℝ) → Prop}
    (h : ∀ᶠ z in nhds x, P z) : ∀ᶠ t : ℝ in nhds 0, P (x + t • u) := by
  have hc : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • u) (nhds 0) (nhds x) := by
    simpa using (hc.continuousAt (x := 0)).tendsto
  exact ht.eventually h

theorem transverse (sa : SGN_A) (wd : WBA_D) {q v0 : Q.B →₀ ℝ}
    (hout : Out Q q v0) {j : Q.B} {v : Q.B →₀ ℝ}
    (hv : InCl Q q v0 v) (hn : L Q F (simpleRoot j) ⇑v < 0)
    {y : Q.B →₀ ℝ} (hy : y ∈ SNV.Yc Q q v0) (hp : 0 < L Q F (simpleRoot j) ⇑y) :
    ∃ b : Q.B → ℝ, L Q F (simpleRoot j) b < 0 ∧
      ∀ g ∈ Nq Q q, 0 < L Q F g b := by
  classical
  let f := L Q F (simpleRoot j)
  have hc : Continuous f := f.continuous_of_finiteDimensional
  have hn' : ∀ᶠ x in nhds ⇑v, f x < 0 := (isOpen_lt hc continuous_const).mem_nhds hn
  obtain ⟨x,hx,hfx⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually hn').exists
  have hsa := sa Q q v0 hout
  obtain ⟨z,hz,hfz⟩ := hsa.2.1.isPreconnected.intermediate_value hx
    (show ⇑y ∈ Yf Q q v0 from hy) hc.continuousOn (show (0 : ℝ) ∈ Icc (f x) (f ⇑y) from ⟨hfx.le,hp.le⟩)
  have hz' : vec Q z ∈ SNV.Yc Q q v0 := by change ⇑(vec Q z) ∈ Yf Q q v0; simpa
  have hfz' : epsJ F * bf Q (simpleRoot j) (vec Q z) = 0 := by
    rw [← L_coe,coe_vec]; exact hfz
  have hq : 0 ≤ bf Q (simpleRoot j) q := by
    by_contra! h
    apply (hsa.2.2.2.1 _ hz').1
    refine ⟨simpleRoot j, ⟨U09pAux.simple_positive Q j,h⟩, (wd Q).2 j _ ?_⟩
    exact (mul_eq_zero.mp hfz').resolve_left (by cases F <;> norm_num [epsJ])
  let b0 : Q.B → ℝ := -(epsJ F) • ⇑q
  have eb (g : Q.B →₀ ℝ) : L Q F g b0 = -bf Q g q := by
    simp only [b0,map_smul,L_coe,smul_eq_mul]
    cases F <;> simp [epsJ]
  have near : ∀ᶠ t : ℝ in nhds 0, ∀ g ∈ Nq Q q, 0 < -bf Q g q - t * g j := by
    apply (Filter.eventually_all_finite ((F70.Ncp.roots_finite Q.cs).subset
      (show Nq Q q ⊆ roots Q.cs from fun _ hg => hg.1.1))).mpr
    intro g hg
    have hc' : Continuous (fun t : ℝ => -bf Q g q - t * g j) := by fun_prop
    have hgq : bf Q g q < 0 := hg.2
    exact (isOpen_lt continuous_const hc').mem_nhds (by simpa using hgq)
  obtain ⟨t,ht,htg⟩ := small_positive near
  refine ⟨b0 - t • om Q F j,?_,?_⟩
  · rw [map_sub,eb,map_smul,L_simple_om,ite_eq_left rfl,smul_eq_mul,mul_one]
    linarith
  · intro g hg
    simpa only [map_sub,map_smul,eb,L_om,smul_eq_mul] using htg g hg

/-- Inside a ball where no new walls occur, the weak positive half-spaces of
the active walls lie in the component closure once the strict side meets it. -/
theorem side_closure (wd : WBA_D) {q v0 : Q.B →₀ ℝ} {w a z : Q.B → ℝ} {r : ℝ}
    (localWalls : ∀ x ∈ Metric.ball w r, ∀ g, IsPosRoot Q g →
      x ∈ SigmaT Q g → w ∈ SigmaT Q g)
    (ha : a ∈ Metric.ball w r) (haY : a ∈ Yf Q q v0)
    (hapos : ∀ g ∈ Nq Q q, w ∈ SigmaT Q g → 0 < L Q F g a)
    (hz : z ∈ Metric.ball w r)
    (hzpos : ∀ g ∈ Nq Q q, w ∈ SigmaT Q g → 0 ≤ L Q F g z) :
    z ∈ closure (Yf Q q v0) := by
  let K : Set (Q.B → ℝ) := {x | x ∈ Metric.ball w r ∧
    ∀ g ∈ Nq Q q, w ∈ SigmaT Q g → 0 < L Q F g x}
  have hK : Convex ℝ K := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy c e hc he hce
    refine ⟨convex_ball w r hx.1 hy.1 hc.le he.le hce,?_⟩
    intro g hg hgw
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_pos (mul_pos hc (hx.2 g hg hgw)) (mul_pos he (hy.2 g hg hgw))
  have hsub : K ⊆ (ZN Q (Nq Q q))ᶜ := by
    intro x hx hbad
    obtain ⟨g,hg,hgx⟩ := hbad
    have hgw := localWalls x hx.1 g hg.1 hgx
    exact (hx.2 g hg hgw).ne' (wall_zero Q F wd hg.1 hgx)
  have hKY : K ⊆ Yf Q q v0 := by
    unfold Yf
    rw [connectedComponentIn_eq haY]
    exact hK.isPreconnected.subset_connectedComponentIn ⟨ha,hapos⟩ hsub
  refine closure_mono (s := openSegment ℝ a z) (t := Yf Q q v0) ?_
    (segment_subset_closure_openSegment (right_mem_segment ℝ a z))
  rintro x ⟨c,e,hc,he,hce,rfl⟩
  apply hKY
  refine ⟨convex_ball w r ha hz hc.le he.le hce,?_⟩
  intro g hg hgw
  simp only [map_add,map_smul,smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos hc (hapos g hg hgw))
    (mul_nonneg he.le (hzpos g hg hgw))

theorem facet_side (sb : SGN_B) (sa : SGN_A) {A : Set Q.B} {q v0 d v : Q.B →₀ ℝ}
    (hs : NSupp Q A q) (hout : Out Q q v0) (hd : d ∈ Nq Q q)
    (hpos : ∀ y ∈ SNV.Yc Q q v0, 0 < epsJ F * bf Q d y)
    (hv : InCl Q q v0 v) (hr : Ro Q A v = {d}) :
    ∀ᶠ x in nhds ⇑v, 0 < L Q F d x → x ∈ Yf Q q v0 := by
  obtain ⟨s,hsgn,hsp,hl,_⟩ := sb Q A q v0 hs hout d hd v hv hr
  have h0 := (sa Q q v0 hout).2.2.1
  have he := hpos v0 h0
  have he' := hsp v0 h0
  have eq : s = epsJ F := by
    rcases hsgn with rfl | rfl <;> cases F <;> norm_num [epsJ] at * <;> linarith
  simpa only [eq,L,LinearMap.smul_apply,smul_eq_mul] using hl

/-- Move a singleton-wall witness past one negative simple-root coordinate. -/
theorem move_one (hw : WBA_ALL) (hsign : SGN_ALL) {A : Set Q.B}
    {q v0 d v : Q.B →₀ ℝ} (hs : NSupp Q A q) (hout : Out Q q v0)
    (hd : d ∈ Nq Q q) (hpos : ∀ y ∈ SNV.Yc Q q v0, 0 < epsJ F * bf Q d y)
    (hv : InCl Q q v0 v) (hr : Ro Q A v = {d}) {j : Q.B} (hj : InJ Q F j)
    (hn : L Q F (simpleRoot j) ⇑v < 0)
    (hplus : ∃ y ∈ SNV.Yc Q q v0, 0 < epsJ F * bf Q (simpleRoot j) y) :
    ∃ u, InCl Q q v0 u ∧ Ro Q A u = {d} ∧ 0 < L Q F (simpleRoot j) ⇑u ∧
      ∀ i ≠ j, L Q F (simpleRoot i) ⇑u = L Q F (simpleRoot i) ⇑v := by
  classical
  obtain ⟨wa,wb,_,wd,we,_⟩ := hw
  obtain ⟨sa,sb,sc,_⟩ := hsign
  obtain ⟨y,hy,hyj⟩ := hplus
  let f := L Q F (simpleRoot j)
  let l := f ⇑v
  let o := om Q F j
  let w : Q.B → ℝ := ⇑v + (-l) • o
  have fo : f o = 1 := (L_simple_om Q F j j).trans (ite_eq_left rfl)
  have fw : f w = 0 := by simp [w,l,map_smul,smul_eq_mul,fo]
  have drm : d ∈ Ro Q A v := hr.symm ▸ mem_singleton d
  have dj : d j = 0 := wa Q F j v hj (by rwa [← L_coe]) d hd.1 drm.2.2
  have dz := wall_zero Q F wd hd.1 drm.2.2
  have dw : w ∈ SigmaT Q d := wall_shift Q F wb hd.1 dj drm.2.2 (-l)
  obtain ⟨b,hbj,hb⟩ := transverse Q F sa wd hout hv hn hy (by rwa [L_coe])
  have walls := we Q (vec Q w)
  rw [coe_vec] at walls
  obtain ⟨r,hr0,hrball⟩ := Metric.mem_nhds_iff.mp walls
  have localWalls : ∀ x ∈ Metric.ball w r, ∀ g, IsPosRoot Q g →
      x ∈ SigmaT Q g → w ∈ SigmaT Q g := fun _ hx => hrball hx
  have ballNear : ∀ᶠ x in nhds w, x ∈ Metric.ball w r := Metric.ball_mem_nhds w hr0
  have side := facet_side Q F sb sa hs hout hd hpos hv hr
  obtain ⟨p,hp,hpv,hpw⟩ := small_positive
    ((line_near Q ⇑v b side).and (line_near Q w b ballNear))
  let a := w + p • b
  have sourceY : ⇑v + p • b ∈ Yf Q q v0 := hpv (by
    simp only [map_add,map_smul,smul_eq_mul,dz,zero_add]
    exact mul_pos hp (hb d hd))
  have aY : a ∈ Yf Q q v0 := by
    have hn1 : f (⇑v + p • b) < 0 := by
      rw [map_add,map_smul,smul_eq_mul]
      exact add_neg hn (mul_neg_of_pos_of_neg hp hbj)
    have hn2 : f (⇑v + p • b) + -l < 0 := by
      simp only [l,map_add,map_smul,smul_eq_mul]
      linarith [mul_neg_of_pos_of_neg hp hbj]
    have h := component_shift Q F sc hout hj sourceY hn1 hn2
    simpa only [a,w,o,add_assoc,add_comm,add_left_comm] using h
  obtain ⟨t,ht,htw⟩ := small_positive (line_near Q w o ballNear)
  let z := w + t • o
  have eval_z (g : Q.B →₀ ℝ) : L Q F g z = L Q F g w + t * g j := by
    change L Q F g (w + t • om Q F j) = _
    rw [map_add,map_smul,L_om,smul_eq_mul]
  have hzcl : z ∈ closure (Yf Q q v0) := by
    refine side_closure Q F wd localWalls hpw aY ?_ htw ?_
    · intro g hg hgw
      have hzero := wall_zero Q F wd hg.1 hgw
      simp only [map_add,map_smul,smul_eq_mul,hzero,zero_add]
      exact mul_pos hp (hb g hg)
    · intro g hg hgw
      have hzero := wall_zero Q F wd hg.1 hgw
      rw [eval_z,hzero,zero_add]
      exact mul_nonneg ht.le (hg.1.2 j)
  have dzWall : z ∈ SigmaT Q d := wall_shift Q F wb hd.1 dj dw t
  refine ⟨vec Q z,?_,?_,?_,?_⟩
  · change ⇑(vec Q z) ∈ closure (Yf Q q v0)
    simpa using hzcl
  · apply Set.Subset.antisymm
    · intro g hg
      have hgz : z ∈ SigmaT Q g := by simpa using hg.2.2
      have hgw := localWalls z htw g hg.1 hgz
      have hzero := wall_zero Q F wd hg.1 hgz
      have hwzero := wall_zero Q F wd hg.1 hgw
      rw [eval_z,hwzero,zero_add] at hzero
      have gj := (mul_eq_zero.mp hzero).resolve_left ht.ne'
      have back := wall_shift Q F wb hg.1 gj hgw l
      have hgv : ⇑v ∈ SigmaT Q g := by simpa [w,o,add_assoc] using back
      rw [← hr]
      exact ⟨hg.1,hg.2.1,hgv⟩
    · apply singleton_subset_iff.mpr
      exact ⟨hd.1,hs d hd,by simpa using dzWall⟩
  · rw [coe_vec]
    change 0 < f (w + t • o)
    simpa [map_smul,smul_eq_mul,fw,fo] using ht
  · intro i hi
    rw [coe_vec Q z,eval_z]
    have iz : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot,hi]
    change L Q F (simpleRoot i) (⇑v + (-l) • om Q F j) + t * (simpleRoot i) j = _
    rw [map_add,map_smul,L_om,iz,smul_zero,mul_zero,add_zero,add_zero]

theorem move_facet (hw : WBA_ALL) (sg : SGN_ALL) : HMV_A := by
  classical
  intro Q F A q v0 hs hout d hd hplus
  obtain ⟨hd,⟨v,hv,hr⟩,hpos⟩ := hd
  let B := Finset.univ.filter (fun j : Q.B => j ∈ A ∧ InJ Q F j ∧ simpleRoot j ≠ d)
  have move (S : Finset Q.B) (hS : S ⊆ B) :
      ∃ u, InCl Q q v0 u ∧ Ro Q A u = {d} ∧
        ∀ i ∈ S, 0 < L Q F (simpleRoot i) ⇑u := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v,hv,hr,by simp⟩
    | @insert j S hjS ih =>
      obtain ⟨u,hu,hru,huS⟩ := ih (Finset.Subset.trans (Finset.subset_insert j S) hS)
      have hj := (Finset.mem_filter.mp (hS (Finset.mem_insert_self j S))).2
      by_cases hp : 0 < L Q F (simpleRoot j) ⇑u
      · exact ⟨u,hu,hru,fun i hi => (Finset.mem_insert.mp hi).elim
          (fun e => e ▸ hp) (huS i)⟩
      · have hn : L Q F (simpleRoot j) ⇑u < 0 := by
          apply lt_of_le_of_ne (le_of_not_gt hp)
          intro hz
          rw [L_coe] at hz
          have hz' := (mul_eq_zero.mp hz).resolve_left (by cases F <;> norm_num [epsJ])
          have hjmem : simpleRoot j ∈ Ro Q A u := by
            refine ⟨U09pAux.simple_positive Q j,?_,(hw.2.2.2.1 Q).2 j u hz'⟩
            intro i hi
            have hne : j ≠ i := fun e => hi (e ▸ hj.1)
            simp [simpleRoot,hne]
          rw [hru] at hjmem
          exact hj.2.2 (Set.mem_singleton_iff.mp hjmem)
        obtain ⟨z,hz,hrz,hzj,hzi⟩ :=
          move_one Q F hw sg hs hout hd hpos hu hru hj.2.1 hn (hplus j hj.1 hj.2.1 hj.2.2)
        refine ⟨z,hz,hrz,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hzj
        · rw [hzi i (fun e => hjS (e ▸ hi))]
          exact huS i hi
  obtain ⟨u,hu,hru,hB⟩ := move B (Finset.Subset.refl _)
  refine ⟨u,hu,hru,?_⟩
  intro j hj hjJ hne
  rw [← L_coe]
  exact hB j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hjJ,hne⟩)

end HXHMVAux

theorem HMV.unitProof_HMV : HMV.UNIT_HMV := by
  exact HXHMVAux.move_facet

namespace ROA

def UNIT_ROA : Prop := HXU06.CF91 → DEFM.DEFM_A → DEFM.DEFM_B → DEFM.DEFM_C → DEFM.DEFM_D → HRT.WBA_ALL → HRT.ROT_A ∧ HRT.ROT_B

end ROA

namespace HXROAAux

open F1 F16 F18 HXRF RSIDE HRT

open DIMC HXU06

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : Refl)

local notation "V" => (Q.B →₀ ℝ)

theorem flip_class (i : Q.B) : InJ Q (HRT.flip F) i ↔ ¬ InJ Q F i := by
  rw [HXSLCAux.inJ_col, HXSLCAux.inJ_col]
  cases F <;> cases Q.chi.colour i <;> decide

theorem flip_form (x y : V) : EF Q (HRT.flip F) x y = EF Q F y x := by
  classical
  unfold EF
  simp only [flip_class, not_not]
  congr 1
  · simp only [mul_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [show bf Q (simpleRoot k) (simpleRoot j) = bf Q (simpleRoot j) (simpleRoot k) from
      U09b2Aux.pair_comm Q _ _]
    ring

open Classical in
noncomputable def nodes (A : Set Q.B) : Finset Q.B :=
  Finset.univ.filter (fun j => j ∈ A ∧ InJ Q F j)

@[simp] theorem mem_nodes (A : Set Q.B) (i : Q.B) :
    i ∈ nodes Q F A ↔ i ∈ A ∧ InJ Q F i := by classical simp [nodes]

theorem same_colour (A : Set Q.B) {i : Q.B} (hi : i ∈ nodes Q F A) :
    Q.chi.colour i = jcol F := (HXSLCAux.inJ_col Q F i).1 ((mem_nodes Q F A i).1 hi).2

theorem nodes_comm (A : Set Q.B) : (↑(nodes Q F A) : Set Q.B).Pairwise
    (Function.onFun Commute Q.cs.simple) :=
  fun i hi j hj _ => Q.chi.comm i j ((same_colour Q F A hi).trans (same_colour Q F A hj).symm)

noncomputable def rotation (A : Set Q.B) : Q.G :=
  (nodes Q F A).noncommProd Q.cs.simple (nodes_comm Q F A)

theorem act (A : Set Q.B) (x : V) : cA Q F A x = grp Q (rotation Q F A) x :=
  (F9.Bic.noncommProd_apply Q.cs (F16.Glue.toF9 Q.chi) (jcol F) x
    (nodes Q F A) (fun _ => same_colour Q F A) (nodes_comm Q F A)).symm

theorem twice (A : Set Q.B) (x : V) : cA Q F A (cA Q F A x) = x := by
  have h : rotation Q F A * rotation Q F A = 1 :=
    F7.CC.noncommProd_mul_self_of_forall _ _ _ (fun i _ => Q.cs.simple_mul_simple_self i)
  simp only [act]
  rw [← U09b2Aux.group_mul, h]
  simp [grp]

theorem isometry (A : Set Q.B) (x y : V) : bf Q (cA Q F A x) (cA Q F A y) = bf Q x y := by
  simp only [act]
  exact F16.Glue.geometricForm_geometricRepresentation Q.cs _ x y

theorem supports (A : Set Q.B) {x : V} (hx : Supp Q A x) : Supp Q A (cA Q F A x) := by
  classical
  intro i hi
  rw [cA, Finsupp.sub_apply, Finsupp.finsetSum_apply, hx i hi, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hji : j ≠ i := fun e => hi (e ▸ (Finset.mem_filter.mp hj).2.1)
  simp [simpleRoot, Ne.symm hji]

theorem pos_rotate (A : Set Q.B) {g : V} (hg : IsPosRoot Q g) (hs : Supp Q A g)
    (hn : ¬ AJ Q F A g) : IsPosRoot Q (cA Q F A g) ∧ ¬ AJ Q F A (cA Q F A g) := by
  classical
  have hne (i : Q.B) (hi : Q.chi.colour i = jcol F) : g ≠ simpleRoot i := by
    intro he
    by_cases ha : i ∈ A
    · exact hn ⟨i,ha,(HXSLCAux.inJ_col Q F i).2 hi,he⟩
    · have := hs i ha
      simp [he,simpleRoot] at this
  let s := nodes Q F A
  have hw : rotation Q F A = Q.cs.wordProd s.toList := by
    exact F26.Glue.noncommProd_eq_prod_toList s Q.cs.simple _
  have h := F20.TauApi.TauInt.wordProd_mem_positiveRoots Q.cs (F20.Glue.ofF16 Q.chi) (jcol F)
    s.toList (fun i hi => same_colour Q F A (Finset.mem_toList.mp hi)) g hg hne
  rw [act,hw]
  exact ⟨h.1,fun ⟨i,_,hi,e⟩ => h.2 i ((HXSLCAux.inJ_col Q F i).1 hi) e⟩

noncomputable def rightForm (h : DEFM.DEFM_A) (x : V) : V →ₗ[ℝ] ℝ where
  toFun := EF Q F x
  map_add' := (h Q F).2.1 x
  map_smul' := fun a y => ((h Q F).2.2.1 a x y).2

theorem restricted_right (h : DEFM.DEFM_A) (b : DEFM.DEFM_B) (A : Set Q.B)
    {x : V} (hx : Supp Q A x) (y : V) :
    EF Q F x (cA Q F A y) = EF Q F x (grp Q (cJ Q F) y) := by
  classical
  let L := rightForm Q F h x
  change L (cA Q F A y) = L (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (jcol F)) y)
  rw [cA,F44.Bridge.prod_apply]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,same_colour Q F A hi⟩
  · intro i hi hn
    have hj := (HXSLCAux.inJ_col Q F i).2 (Finset.mem_filter.mp hi).2
    have ha : i ∉ A := fun ha => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hj⟩)
    change _ * EF Q F x (simpleRoot i) = 0
    rw [((b Q F i x).2 hj).1,hx i ha,zero_div,mul_zero]

theorem form_rotate (h : DEFM.DEFM_A) (b : DEFM.DEFM_B) (c : DEFM.DEFM_C)
    (A : Set Q.B) {x y : V} (hx : Supp Q A x) (hy : Supp Q A y) :
    EF Q F (cA Q F A x) (cA Q F A y) = EF Q F y x := by
  have sym (u v : V) (hu : Supp Q A u) (hv : Supp Q A v) :
      EF Q F u (cA Q F A v) = EF Q F v (cA Q F A u) := by
    rw [restricted_right Q F h b A hu, restricted_right Q F h b A hv]
    have e := c Q F (jcol F) (grp Q (cJ Q F) v) u
    have hh : grp Q (Q.chi.prod (jcol F)) (grp Q (cJ Q F) v) = v :=
      F20.TauApi.TauInt.prod_prod_apply Q.cs (F20.Glue.ofF16 Q.chi) _ v
    rw [hh] at e
    exact e.symm
  simpa only [twice] using sym _ _ (supports Q F A hx) hy

theorem rot_a (h : DEFM.DEFM_A) (b : DEFM.DEFM_B) (c : DEFM.DEFM_C) : ROT_A := by
  intro Q F A
  exact ⟨by cases F <;> norm_num [HRT.flip, epsJ],flip_class Q F,flip_form Q F,
    fun _ _ => form_rotate Q F h b c A,fun _ => supports Q F A,twice Q F A,isometry Q F A,
    fun _ => pos_rotate Q F A⟩

open WAL

theorem first_coeff {p q : V} (hp : IsPosRoot Q p) (hq : IsPosRoot Q q) (hne : p ≠ q)
    {a b c d : ℝ} (h : a • p + b • q = c • p + d • q) : a = c := by
  obtain ⟨v,_,hq0,hp0⟩ := HXWALAux.separating_label Q Refl.S RSALL.slices hq hp hne
  have e := congrArg (fun r => bf Q r (lam Q v)) h
  unfold bf at hq0 hp0
  simp only [bf,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hq0,mul_zero,add_zero] at e
  exact mul_right_cancel₀ hp0 e

theorem coeff_nonneg {p q : V} (h : BasicPair Q p q) {a b : ℝ}
    (hr : IsPosRoot Q (a • p + b • q)) : 0 ≤ a ∧ 0 ≤ b := by
  obtain ⟨c,d,hc,hd,e⟩ := h.2.2.2 _ hr (Submodule.mem_span_pair.2 ⟨a,b,rfl⟩)
  have e₁ := first_coeff Q h.1 h.2.1 h.2.2.1 e
  have e₂ := first_coeff Q h.2.1 h.1 h.2.2.1.symm
    (show b • q + a • p = d • q + c • p by simpa only [add_comm (b • q),add_comm (d • q)] using e)
  exact ⟨e₁ ▸ hc,e₂ ▸ hd⟩

theorem reflect_root {q g : V} (hq : q ∈ roots Q.cs) (hg : g ∈ roots Q.cs) :
    g - (2 * bf Q q g) • q ∈ roots Q.cs := by
  obtain ⟨w,i,rfl⟩ := hq
  have eqn : g - (2 * bf Q (grp Q w (simpleRoot i)) g) • grp Q w (simpleRoot i) =
      grp Q (w * Q.cs.simple i * w⁻¹) g := (F8.Roots.conj_apply Q.cs w i g).symm
  change g - (2 * bf Q (grp Q w (simpleRoot i)) g) • grp Q w (simpleRoot i) ∈ roots Q.cs
  rw [eqn]
  exact F8.Bridge.geometricRepresentation_mem_roots Q.cs _ hg

theorem obtuse {p q : V} (h : BasicPair Q p q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : IsPosRoot Q (a • p + b • q)) : bf Q q p < 0 := by
  by_contra! hn
  let d := b - 2 * bf Q q (a • p + b • q)
  have hqq : F16.CoxeterMatrix.geometricForm Q.M q q = 1 :=
    F8.Roots.form_self_of_mem_roots Q.cs h.2.1.1
  have hd : d < 0 := by
    dsimp [d,bf]
    simp only [map_add,map_smul,smul_eq_mul,hqq,mul_one]
    unfold bf at hn
    nlinarith [mul_nonneg ha.le hn]
  have er : (a • p + b • q) - (2 * bf Q q (a • p + b • q)) • q = a • p + d • q := by
    dsimp [d]
    rw [sub_smul]
    abel
  have hr := er ▸ reflect_root Q h.2.1.1 hg.1
  rcases U09b2Aux.sign_root Q hr with ht | ht
  · exact hd.not_ge (coeff_nonneg Q h ⟨hr,ht⟩).2
  · have neg : IsPosRoot Q (-(a • p + d • q)) :=
      ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr,fun i => neg_nonneg.mpr (ht i)⟩
    rw [neg_add_rev,add_comm,← neg_smul,← neg_smul] at neg
    exact (neg_lt_zero.mpr ha).not_ge (coeff_nonneg Q h neg).1

abbrev Earlier (p q : V) := ∃ s, s ≤ Q.chi.order ∧ InInv Q (xw Q F s) p ∧ ¬ InInv Q (xw Q F s) q

theorem earlier_asymm {p q : V} (he : Earlier Q F p q) : ¬ Earlier Q F q p := by
  obtain ⟨s,hs,hp,hq⟩ := he
  rintro ⟨t,ht,hq',hp'⟩
  rcases le_total s t with h | h
  · exact hp' ((RSALL.slices.1 Q F).1 _ _ _ h ht hp)
  · exact hq ((RSALL.slices.1 Q F).1 _ _ _ h hs hq')

theorem form_of_not_earlier (d : DEFM.DEFM_D) {p q : V} (hp : IsPosRoot Q p)
    (hq : IsPosRoot Q q) (hne : p ≠ q) (he : ¬ Earlier Q F q p) : 0 ≤ EF Q F p q := by
  classical
  let P := fun s => InInv Q (xw Q F s) p
  have last : P Q.chi.order := (RSALL.slices.1 Q F).2.1 _ hp
  have ex : ∃ s, P s := ⟨_,last⟩
  let m := Nat.find ex
  have hm : P m := Nat.find_spec ex
  have hle : m ≤ Q.chi.order := Nat.find_min' ex last
  have h0 : ¬ P 0 := by
    intro hi
    have hn := hi.2
    change IsNegRoot Q (grp Q (xw Q F 0)⁻¹ p) at hn
    have neg : IsNegRoot Q p := by simpa [xw,alt,grp] using hn
    exact HXSLCAux.neg_not_pos Q neg hp.2
  have h1 : 1 ≤ m := Nat.pos_of_ne_zero (fun e => h0 (e ▸ hm))
  have prev : ¬ P (m - 1) := Nat.find_min ex (show m - 1 < m by omega)
  exact (d Q F m p q h1 hle hq hne hm prev
    (fun h => he ⟨_,by omega,h,prev⟩)).1

theorem negative_order (a₀ : DEFM.DEFM_A) (d : DEFM.DEFM_D)
    {p q g : V} (hg : IsPosRoot Q g) (h : NonBasic Q F g p q) : EF Q F q p < 0 := by
  obtain ⟨h,⟨a,b,ha,hb,rfl⟩,order⟩ := h
  have hqp := obtuse Q h ha hb hg
  have hnon := form_of_not_earlier Q F d h.1 h.2.1 h.2.2.1 (earlier_asymm Q F order)
  linarith [(a₀ Q F).2.2.2 q p]

theorem rotate_combo (A : Set Q.B) (a b : ℝ) (p q : V) :
    cA Q F A (a • p + b • q) = a • cA Q F A p + b • cA Q F A q := by
  simp only [act,map_add,map_smul]

theorem rotate_simple (A : Set Q.B) {i : Q.B} (hi : i ∈ A) (hj : InJ Q F i) :
    cA Q F A (simpleRoot i) = -simpleRoot i := by
  classical
  rw [cA,Finset.sum_eq_single i]
  · have h : bf Q (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self _
    rw [h,mul_one]
    module
  · intro j hj' hne
    have hc := (HXSLCAux.inJ_col Q F j).1 (Finset.mem_filter.mp hj').2.2
    have hz : bf Q (simpleRoot j) (simpleRoot i) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hne
        (hc.trans ((HXSLCAux.inJ_col Q F i).1 hj).symm)
    rw [hz,mul_zero,zero_smul]
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩)).elim

theorem supp_left (A : Set Q.B) {p q : V} {a b : ℝ} (hp : IsPosRoot Q p)
    (hq : IsPosRoot Q q) (ha : 0 < a) (hb : 0 ≤ b) (hs : Supp Q A (a • p + b • q)) :
    Supp Q A p := by
  intro i hi
  have hz := hs i hi
  change a * p i + b * q i = 0 at hz
  exact le_antisymm (le_of_not_gt fun h => by
    linarith [mul_pos ha h,mul_nonneg hb (hq.2 i)]) (hp.2 i)

theorem simple_in_plane {p q : V} (h : BasicPair Q p q) {i : Q.B}
    (hi : simpleRoot i ∈ Submodule.span ℝ ({p,q} : Set V)) :
    p = simpleRoot i ∨ q = simpleRoot i := by
  have hr : IsPosRoot Q (simpleRoot i) := F8.Inv.simpleRoot_mem_positiveRoots Q.cs i
  obtain ⟨a,b,ha,hb,he⟩ := h.2.2.2 _ hr hi
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0,zero_smul,zero_add] at he
    exact Or.inr (HXWALAux.pos_eq_of_multiple Q hr h.2.1 b he).symm
  · have hs : Supp Q {i} (a • p + b • q) := by
      rw [← he]
      intro j hj
      have ne : j ≠ i := hj
      simp [simpleRoot,ne]
    exact Or.inl (F8.Inv.eq_simpleRoot_of_support Q.cs h.1.1 h.1.2 i
      (fun j hj => supp_left Q {i} h.1 h.2.1 hpos hb hs j hj))

theorem rotate_basic (A : Set Q.B) {p q : V} (h : BasicPair Q p q)
    (hp : Supp Q A p) (hq : Supp Q A q) (np : ¬ AJ Q F A p) (nq : ¬ AJ Q F A q) :
    BasicPair Q (cA Q F A q) (cA Q F A p) := by
  refine ⟨(pos_rotate Q F A h.2.1 hq nq).1,(pos_rotate Q F A h.1 hp np).1,?_,?_⟩
  · intro e
    exact h.2.2.1 (by simpa only [twice] using congrArg (cA Q F A) e.symm)
  intro r hr hm
  obtain ⟨u,v,he⟩ := Submodule.mem_span_pair.1 hm
  have hs : Supp Q A r := by
    intro i hi
    rw [← he]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      supports Q F A hq i hi,supports Q F A hp i hi,mul_zero,add_zero]
  have ht : cA Q F A r = v • p + u • q := by
    rw [← he,rotate_combo,twice,twice,add_comm]
  have hm' : cA Q F A r ∈ Submodule.span ℝ ({p,q} : Set V) :=
    Submodule.mem_span_pair.2 ⟨v,u,ht.symm⟩
  have nr : ¬ AJ Q F A r := by
    rintro ⟨i,hi,hj,e⟩
    rw [e,rotate_simple Q F A hi hj] at hm'
    have hm'' := (Submodule.neg_mem_iff _).mp hm'
    rcases simple_in_plane Q h hm'' with eq | eq
    · exact np ⟨i,hi,hj,eq⟩
    · exact nq ⟨i,hi,hj,eq⟩
  obtain ⟨a,b,ha,hb,e⟩ := h.2.2.2 _ (pos_rotate Q F A hr hs nr).1 hm'
  refine ⟨b,a,hb,ha,?_⟩
  calc r = cA Q F A (cA Q F A r) := (twice Q F A r).symm
    _ = _ := by rw [e,rotate_combo,add_comm]

theorem pair_rotate (A : Set Q.B) (p y : V) :
    bf Q p (-cA Q F A y) = -bf Q (cA Q F A p) y := by
  have e := isometry Q F A (cA Q F A p) y
  rw [twice] at e
  simpa [bf] using congrArg Neg.neg e

theorem rot_b (cf : CF91) (hf : DEFM.DEFM_A) (hb : DEFM.DEFM_B) (hc : DEFM.DEFM_C)
    (hd : DEFM.DEFM_D) : ROT_B := by
  intro Q F A y g side hg hs hn hy
  let C := cA Q F A
  have hcg := (pos_rotate Q F A hg hs hn).1
  have walls := (RSALL.walls cf).1 Q F
  rw [(walls g hg).1] at hy
  rw [(walls _ hcg).1]
  have hgy : bf Q g y = 0 := (HXREAAux.eval_coe Q g y).symm.trans hy.1
  constructor
  · rw [HXREAAux.eval_coe,pair_rotate,twice,hgy,neg_zero]
  intro p q h
  rw [HXREAAux.eval_coe,pair_rotate]
  change epsJ F * -bf Q (C p) y ≤ 0
  have e_neg := negative_order Q F hf hd hcg h
  obtain ⟨bas,⟨a,b,ha,hb',eqn⟩,ord⟩ := h
  have s : Supp Q A (a • p + b • q) := eqn ▸ supports Q F A hs
  have sp := supp_left Q A bas.1 bas.2.1 ha hb'.le s
  have sq := supp_left Q A bas.2.1 bas.1 hb' ha.le (by simpa only [add_comm (b • q)] using s)
  have np : ¬ AJ Q F A p := by
    rintro ⟨j,_,hj,rfl⟩
    rw [((hb Q F j q).2 hj).1] at e_neg
    linarith [bas.2.1.2 j]
  have e : g = a • C p + b • C q := by
    simpa only [twice,rotate_combo,C] using congrArg (cA Q F A) eqn
  have cut : epsJ F * bf Q (C q) y ≤ 0 := by
    by_cases nq : AJ Q F A q
    · obtain ⟨j,hj,hJ,rfl⟩ := nq
      dsimp only [C]
      rw [rotate_simple Q F A hj hJ]
      simpa [bf] using (neg_nonpos.mpr (side j hj hJ))
    · have basic := rotate_basic Q F A bas sp sq np nq
      have neg : EF Q F (C p) (C q) < 0 := by
        rw [form_rotate Q F hf hb hc A sp sq]
        exact e_neg
      have before : Earlier Q F (C q) (C p) := by
        by_contra hno
        exact neg.not_ge (form_of_not_earlier Q F hd basic.2.1 basic.1 basic.2.2.1.symm hno)
      have nb : NonBasic Q F g (C q) (C p) :=
        ⟨basic,⟨b,a,hb',ha,by rw [add_comm]; exact e⟩,before⟩
      simpa only [HXREAAux.eval_coe] using hy.2 _ _ nb
  have lin : a * bf Q (C p) y + b * bf Q (C q) y = 0 := by
    rw [e] at hgy
    simpa only [bf,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using hgy
  by_contra! bad
  have bad' : epsJ F * bf Q (C p) y < 0 := by linarith
  nlinarith [mul_neg_of_pos_of_neg ha bad',mul_nonpos_of_nonneg_of_nonpos hb'.le cut,
    congrArg (epsJ F * ·) lin]

end HXROAAux

theorem ROA.unitProof_ROA : ROA.UNIT_ROA := by
  intro cf a b c d _
  exact ⟨HXROAAux.rot_a a b c,HXROAAux.rot_b cf a b c d⟩

namespace ROC

def UNIT_ROC : Prop := HRT.WBA_ALL → HRT.SGN_ALL → HRT.ROT_A → HRT.ROT_B → HRT.ROT_C

end ROC

namespace HXROCAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06

open scoped BigOperators Topology

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B)

local notation "V" => Q.B →₀ ℝ

open Classical in
private lemma coord (v : V) (j : Q.B) :
    cA Q F A v j = v j - (if j ∈ A ∧ InJ Q F j then 2 * bf Q (simpleRoot j) v else 0) := by
  classical
  simp [cA, simpleRoot, Finsupp.single_apply]

private lemma c_neg (v : V) : cA Q F A (-v) = -cA Q F A v := by
  classical
  ext j
  simp only [Finsupp.neg_apply, coord]
  by_cases h : j ∈ A ∧ InJ Q F j <;> simp [h, bf]
  ring

private lemma turn_twice (rot : ROT_A) (y : V) :
    -cA Q F A (-cA Q F A y) = y := by
  rw [c_neg, neg_neg, (rot Q F A).2.2.2.2.2.1]

private lemma simple_pair_turn (rot : ROT_A) (y : V) {j : Q.B}
    (hj : j ∈ A) (hJ : InJ Q F j) :
    bf Q (simpleRoot j) (-cA Q F A y) = bf Q (simpleRoot j) y := by
  classical
  have h := congrArg (fun v : V => v j) ((rot Q F A).2.2.2.2.2.1 y)
  change cA Q F A (cA Q F A y) j = y j at h
  rw [coord, coord, ite_eq_left ⟨hj,hJ⟩, ite_eq_left ⟨hj,hJ⟩] at h
  change (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j)) (-cA Q F A y) = _
  rw [map_neg]
  change -bf Q (simpleRoot j) (cA Q F A y) = _
  linarith

private lemma pair_move (rot : ROT_A) (g q : V) :
    bf Q g (cA Q F A q) = bf Q (cA Q F A g) q := by
  have h := (rot Q F A).2.2.2.2.2.2.1 (cA Q F A g) q
  rwa [(rot Q F A).2.2.2.2.2.1] at h

private lemma choose_parameter (rot : ROT_A) (q : V) :
    ∃ q₁, NSupp Q A q₁ ∧ ∀ g : V, Supp Q A g → bf Q g q₁ = bf Q (cA Q F A g) q := by
  classical
  let K := Finset.univ.filter fun k : Q.B => k ∉ A
  let w : V := ∑ k ∈ K, omegaV Q k
  have mass (g : V) : bf Q g w = ∑ k ∈ K, g k := by
    change F16.CoxeterMatrix.geometricForm Q.M g (∑ k ∈ K, omegaV Q k) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => U09b2Aux.omega_pair Q k g
  have ev : ∀ᶠ m : ℝ in Filter.atTop, ∀ g ∈ roots Q.cs,
      IsPosRoot Q g → ¬ Supp Q A g → 0 ≤ bf Q g (cA Q F A q) + m * bf Q g w := by
    apply (Filter.eventually_all_finite (F70.Ncp.roots_finite Q.cs)).mpr
    intro g _
    by_cases hg : IsPosRoot Q g ∧ ¬ Supp Q A g
    · have h := hg.2
      unfold Supp at h
      push Not at h
      obtain ⟨k,hk,hn⟩ := h
      have hp : 0 < bf Q g w := by
        rw [mass]
        exact Finset.sum_pos' (fun i _ => hg.1.2 i)
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, lt_of_le_of_ne (hg.1.2 k) (Ne.symm hn)⟩
      filter_upwards [Filter.eventually_ge_atTop (-bf Q g (cA Q F A q) / bf Q g w)] with m hm
      intro _ _
      linarith [(div_le_iff₀ hp).mp hm]
    · exact Filter.Eventually.of_forall fun _ hp hs => (hg ⟨hp,hs⟩).elim
  obtain ⟨m,hm⟩ := ev.exists
  refine ⟨cA Q F A q + m • w, ?_, ?_⟩
  · intro g hg
    by_contra hs
    have hl := hm g hg.1.1 hg.1 hs
    have hh : bf Q g (cA Q F A q + m • w) < 0 := hg.2
    exact (not_lt_of_ge hl) (by simpa only [bf, map_add, map_smul, smul_eq_mul] using hh)
  · intro g hg
    have hz : bf Q g w = 0 := (mass g).trans (Finset.sum_eq_zero fun k hk => hg k (Finset.mem_filter.mp hk).2)
    calc
      bf Q g (cA Q F A q + m • w) = bf Q g (cA Q F A q) + m * bf Q g w := by simp [bf]
      _ = bf Q (cA Q F A g) q := by rw [hz, mul_zero, add_zero, pair_move Q F A rot]

private def sector : Set (Q.B → ℝ) :=
  ⋂ j : {j : Q.B // j ∈ A ∧ InJ Q F j}, {u | 0 < epsJ F * rootForm Q (simpleRoot j.val) u}

private lemma sector_coe (y : V) : ⇑y ∈ sector Q F A ↔
    ∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) y := by
  simp only [sector, Set.mem_iInter, Set.mem_ofPred_eq, HXREAAux.eval_coe]
  exact ⟨fun h j ha hj => h ⟨j,ha,hj⟩, fun h j => h j j.property.1 j.property.2⟩

private lemma sector_open : IsOpen (sector Q F A) := by
  classical
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt continuous_const (continuous_const.mul (rootForm Q (simpleRoot j.val)).continuous_of_finiteDimensional)

private lemma sector_convex : Convex ℝ (sector Q F A) := by
  apply convex_iInter
  intro j
  exact (convex_Ioi (0 : ℝ)).linear_preimage (epsJ F • rootForm Q (simpleRoot j.val))

open Classical in
private noncomputable def turn (u : Q.B → ℝ) (j : Q.B) : ℝ :=
  -(u j - if j ∈ A ∧ InJ Q F j then 2 * rootForm Q (simpleRoot j) u else 0)

private lemma turn_coe (y : V) : turn Q F A ⇑y = ⇑(-cA Q F A y) := by
  classical
  funext j
  rw [Finsupp.neg_apply, coord]
  simp [turn, HXREAAux.eval_coe]

private lemma turn_continuous : Continuous (turn Q F A) := by
  classical
  apply continuous_pi
  intro j
  by_cases hj : j ∈ A ∧ InJ Q F j
  · simp only [turn, ite_eq_left hj]
    exact ((continuous_apply j).sub (continuous_const.mul (rootForm Q (simpleRoot j)).continuous_of_finiteDimensional)).neg
  · simp only [turn, ite_eq_right hj]
    exact ((continuous_apply j).sub continuous_const).neg

private lemma sector_turn (rot : ROT_A) {y : V} (hy : ⇑y ∈ sector Q F A) :
    ⇑(-cA Q F A y) ∈ sector Q F A := by
  apply (sector_coe Q F A _).mpr
  intro j ha hj
  rw [simple_pair_turn Q F A rot _ ha hj]
  exact (sector_coe Q F A _).mp hy j ha hj

private lemma wall_non_simple (wd : WBA_D) {y g : V} (hy : ⇑y ∈ sector Q F A)
    (hg : IsPosRoot Q g) (hw : ⇑y ∈ SigmaT Q g) : ¬ AJ Q F A g := by
  rintro ⟨j,ha,hj,rfl⟩
  have hp := (sector_coe Q F A _).mp hy j ha hj
  rw [(wd Q).1 _ _ hg hw, mul_zero] at hp
  exact (lt_irrefl _ hp)

private lemma wall_turn (wd : WBA_D) (rot : ROT_A) (rb : ROT_B) {y g : V}
    (hy : ⇑y ∈ sector Q F A) (hg : g ∈ Ro Q A y) : cA Q F A g ∈ Ro Q A (-cA Q F A y) := by
  have hn := wall_non_simple Q F A wd hy hg.1 hg.2.2
  exact ⟨((rot Q F A).2.2.2.2.2.2.2 _ hg.1 hg.2.1 hn).1, (rot Q F A).2.2.2.2.1 _ hg.2.1,
    rb Q F A y g (fun j ha hj => ((sector_coe Q F A _).mp hy j ha hj).le) hg.1 hg.2.1 hn hg.2.2⟩

private lemma wall_back (wd : WBA_D) (rot : ROT_A) (rb : ROT_B) {y g : V}
    (hy : ⇑y ∈ sector Q F A) (hg : g ∈ Ro Q A (-cA Q F A y)) : cA Q F A g ∈ Ro Q A y := by
  have hh := wall_turn Q F A wd rot rb (sector_turn Q F A rot hy) hg
  rwa [turn_twice Q F A rot] at hh

private lemma out_turn (wd : WBA_D) (rot : ROT_A) (rb : ROT_B) {q q₁ y : V}
    (hs : NSupp Q A q₁) (he : ∀ g : V, Supp Q A g → bf Q g q₁ = bf Q (cA Q F A g) q)
    (hy : ⇑y ∈ sector Q F A) (ho : Out Q q y) : Out Q q₁ (-cA Q F A y) := by
  rintro ⟨g,hg,hw⟩
  have hh := wall_back Q F A wd rot rb hy (g := g) ⟨hg.1,hs g hg,hw⟩
  apply ho
  refine ⟨cA Q F A g, ⟨hh.1, ?_⟩, hh.2.2⟩
  change bf Q (cA Q F A g) q < 0
  rw [← he g (hs g hg)]
  exact hg.2

private lemma component_image (sg : SGN_A) (wd : WBA_D) (rot : ROT_A) (rb : ROT_B)
    {q q₁ v₀ y₀ : V} (hs : NSupp Q A q₁)
    (he : ∀ g : V, Supp Q A g → bf Q g q₁ = bf Q (cA Q F A g) q)
    (ho : Out Q q v₀) (hy₀ : y₀ ∈ SNV.Yc Q q v₀) (hp₀ : ⇑y₀ ∈ sector Q F A) :
    turn Q F A '' (Yf Q q v₀ ∩ sector Q F A) ⊆ Yf Q q₁ (-cA Q F A y₀) := by
  have hsg := sg Q q v₀ ho
  have hc := (hsg.2.1.inter (sector_convex Q F A)).isPreconnected.image (turn Q F A)
    (turn_continuous Q F A).continuousOn
  apply hc.subset_connectedComponentIn
  · exact ⟨⇑y₀, ⟨hy₀,hp₀⟩, turn_coe Q F A y₀⟩
  · rintro _ ⟨u,⟨hu,hp⟩,rfl⟩
    obtain ⟨y,rfl⟩ := (U06dAux.toPi Q).surjective u
    change ⇑y ∈ Yf Q q v₀ at hu
    change ⇑y ∈ sector Q F A at hp
    change turn Q F A ⇑y ∉ ZN Q (Nq Q q₁)
    rw [turn_coe]
    exact out_turn Q F A wd rot rb hs he hp (hsg.2.2.2.1 y hu).1

private lemma closure_turn {q q₁ v₀ y₀ v : V}
    (hm : turn Q F A '' (Yf Q q v₀ ∩ sector Q F A) ⊆ Yf Q q₁ (-cA Q F A y₀))
    (hv : InCl Q q v₀ v) (hp : ⇑v ∈ sector Q F A) :
    InCl Q q₁ (-cA Q F A y₀) (-cA Q F A v) := by
  apply mem_closure_iff.mpr
  intro U hU hu
  have hW := (sector_open Q F A).inter (hU.preimage (turn_continuous Q F A))
  have hvW : ⇑v ∈ sector Q F A ∩ turn Q F A ⁻¹' U := ⟨hp, by
    change turn Q F A ⇑v ∈ U
    rwa [turn_coe]⟩
  obtain ⟨z,hzW,hzY⟩ := mem_closure_iff.mp hv _ hW hvW
  exact ⟨turn Q F A z,hzW.2,hm ⟨z,⟨hzY,hzW.1⟩,rfl⟩⟩

private lemma singleton_turn (wd : WBA_D) (rot : ROT_A) (rb : ROT_B) {v d : V}
    (hv : ⇑v ∈ sector Q F A) (hr : Ro Q A v = {d}) :
    Ro Q A (-cA Q F A v) = {cA Q F A d} := by
  have hd : d ∈ Ro Q A v := hr.symm ▸ Set.mem_singleton d
  ext g
  constructor
  · intro hg
    have hh := wall_back Q F A wd rot rb hv hg
    rw [hr, Set.mem_singleton_iff] at hh
    have h := congrArg (cA Q F A) hh
    rwa [(rot Q F A).2.2.2.2.2.1] at h
  · rintro rfl
    exact wall_turn Q F A wd rot rb hv hd

private lemma signed_pair_turn (rot : ROT_A) (d y : V) :
    epsJ (flip F) * bf Q (cA Q F A d) (-cA Q F A y) = epsJ F * bf Q d y := by
  rw [(rot Q F A).1]
  have h : bf Q (cA Q F A d) (-cA Q F A y) = -bf Q d y := by
    change (F16.CoxeterMatrix.geometricForm Q.M _) (-cA Q F A y) = _
    rw [map_neg]
    exact congrArg Neg.neg ((rot Q F A).2.2.2.2.2.2.1 d y)
  rw [h,neg_mul_neg]

private lemma same_side {k s a b : ℝ} (hs : 0 < s * a) (ht : 0 < s * b) (hk : 0 < k * a) :
    0 < k * b := by
  simp only [mul_pos_iff] at *
  grind

private lemma facet_turn (sg : SGN_B) (wd : WBA_D) (rot : ROT_A) (rb : ROT_B)
    {q q₁ v₀ y₀ d v : V} (hs : NSupp Q A q₁)
    (he : ∀ g : V, Supp Q A g → bf Q g q₁ = bf Q (cA Q F A g) q)
    (ho : Out Q q₁ (-cA Q F A y₀)) (hy₁ : -cA Q F A y₀ ∈ SNV.Yc Q q₁ (-cA Q F A y₀))
    (hm : turn Q F A '' (Yf Q q v₀ ∩ sector Q F A) ⊆ Yf Q q₁ (-cA Q F A y₀))
    (hn : d ∈ Nq Q q) (hv : InCl Q q v₀ v) (hr : Ro Q A v = {d}) (hp : ⇑v ∈ sector Q F A) :
    cA Q F A d ∈ Nq Q q₁ ∧
    (∃ u, InCl Q q₁ (-cA Q F A y₀) u ∧ Ro Q A u = {cA Q F A d}) ∧
    ∀ k : ℝ, 0 < k * bf Q (cA Q F A d) (-cA Q F A y₀) →
      ∀ y ∈ SNV.Yc Q q₁ (-cA Q F A y₀), 0 < k * bf Q (cA Q F A d) y := by
  have hd : d ∈ Ro Q A v := hr.symm ▸ Set.mem_singleton d
  have hw := wall_turn Q F A wd rot rb hp hd
  have hn₁ : cA Q F A d ∈ Nq Q q₁ := by
    refine ⟨hw.1,?_⟩
    change bf Q (cA Q F A d) q₁ < 0
    rw [he _ hw.2.1,(rot Q F A).2.2.2.2.2.1]
    exact hn.2
  have hc := closure_turn Q F A hm hv hp
  have hr₁ := singleton_turn Q F A wd rot rb hp hr
  obtain ⟨s,_,hside,_,_⟩ := sg Q A q₁ _ hs ho _ hn₁ _ hc hr₁
  exact ⟨hn₁,⟨_,hc,hr₁⟩,fun _ hk y hy => same_side (hside _ hy₁) (hside y hy) hk⟩

theorem rotate_component (wb : WBA_ALL) (signs : SGN_ALL) (rot : ROT_A) (rb : ROT_B) : ROT_C := by
  classical
  intro Q F A q v₀ _hs₀ ho y₀ hy₀ hp₀
  obtain ⟨q₁,hs,he⟩ := choose_parameter Q F A rot q
  have wd : WBA_D := wb.2.2.2.1
  have sg := signs.1 Q q v₀ ho
  have hp := (sector_coe Q F A y₀).mpr hp₀
  have ho₁ := out_turn Q F A wd rot rb hs he hp (sg.2.2.2.1 _ hy₀).1
  have hm := component_image Q F A signs.1 wd rot rb hs he ho hy₀ hp
  have hy₁ := (signs.1 Q q₁ _ ho₁).2.2.1
  have point (y : Q.B →₀ ℝ) (hy : y ∈ SNV.Yc Q q v₀) (hpy : ⇑y ∈ sector Q F A) :
      -cA Q F A y ∈ SNV.Yc Q q₁ (-cA Q F A y₀) :=
    hm ⟨⇑y,⟨hy,hpy⟩,turn_coe Q F A y⟩
  refine ⟨q₁,hs,fun g _ => he g,ho₁,fun y hy hpy => point y hy ((sector_coe Q F A _).mpr hpy),?_,?_,?_⟩
  · rintro d hd ⟨v,hv,hr,hpv⟩
    obtain ⟨hn,hw,hside⟩ := facet_turn Q F A signs.2.1 wd rot rb hs he ho₁ hy₁ hm hd.1 hv hr
      ((sector_coe Q F A _).mpr hpv)
    refine ⟨hn,hw,hside _ ?_⟩
    rw [signed_pair_turn Q F A rot]
    exact hd.2.2 _ hy₀
  · rintro d hd ⟨v,hv,hr,hpv⟩
    obtain ⟨hn,hw,hside⟩ := facet_turn Q F A signs.2.1 wd rot rb hs he ho₁ hy₁ hm hd.1 hv hr
      ((sector_coe Q F A _).mpr hpv)
    refine ⟨hn,hw,?_⟩
    have hbase : 0 < -epsJ (flip F) * bf Q (cA Q F A d) (-cA Q F A y₀) := by
      rw [neg_mul,signed_pair_turn Q F A rot]
      exact neg_pos.mpr (hd.2.2 _ hy₀)
    intro y hy
    simpa only [neg_mul,neg_pos] using hside _ hbase y hy
  · rintro x hx hns ⟨v,hv,hw,hpv⟩
    have hfv := (sector_coe Q F A _).mpr hpv
    have ht := wall_turn Q F A wd rot rb hfv (g := x) ⟨hx.1,hx.2.1,hw⟩
    refine ⟨ht.1, ht.2.1, ?_, ⟨_,point v hv hfv,ht.2.2⟩⟩
    intro hn
    apply hx.2.2.1
    refine ⟨hx.1,?_⟩
    have hlt : bf Q (cA Q F A x) q₁ < 0 := hn.2
    rwa [he _ ht.2.1,(rot Q F A).2.2.2.2.2.1] at hlt

end HXROCAux

theorem ROC.unitProof_ROC : ROC.UNIT_ROC := by
  exact HXROCAux.rotate_component

namespace DRP

def UNIT_DRP : Prop := HRT.WBA_ALL → HRT.SGN_ALL → HRT.DRP_A

end DRP

namespace HXDRPAux

open F1 F16 F18 HXRF RSIDE HRT

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- One common upper bound for the root thresholds suffices to drop the node. -/
theorem exists_drop (Q : CoxFactor) (j : Q.B) (q : Q.B →₀ ℝ) :
    ∃ q', ∀ g, g ∈ HXU06.Nq Q q' ↔ g ∈ HXU06.Nq Q q ∧ g j = 0 := by
  classical
  let threshold (g : Q.B →₀ ℝ) : ℝ := -(bf Q g q) / g j
  obtain ⟨M, hM⟩ := ((F70.Ncp.roots_finite Q.cs).image threshold).bddAbove
  refine ⟨q + M • omegaV Q j, ?_⟩
  intro g
  have pair : bf Q g (q + M • omegaV Q j) = bf Q g q + M * g j := by
    unfold bf
    rw [map_add, map_smul, smul_eq_mul]
    change _ + M * bf Q g (omegaV Q j) = _
    rw [U09b2Aux.omega_pair Q j g]
  change (IsPosRoot Q g ∧ bf Q g (q + M • omegaV Q j) < 0) ↔
    (IsPosRoot Q g ∧ bf Q g q < 0) ∧ g j = 0
  rw [pair]
  by_cases hz : g j = 0
  · simp [hz]
  · constructor
    · rintro ⟨hg, hneg⟩
      have hj : 0 < g j := lt_of_le_of_ne (hg.2 j) (Ne.symm hz)
      have hbound : -(bf Q g q) / g j ≤ M := hM ⟨g, hg.1, rfl⟩
      have := (div_le_iff₀ hj).mp hbound
      linarith
    · exact fun h => (hz h.2).elim

theorem supp_drop {Q : CoxFactor} {A : Set Q.B} {j : Q.B} {g : Q.B →₀ ℝ}
    (hg : Supp Q A g) (hj : g j = 0) : Supp Q (A \ {j}) g := by
  intro i hi
  by_cases hij : i = j
  · simpa only [hij] using hj
  · exact hg i (fun h => hi ⟨h, hij⟩)

theorem ro_drop {Q : CoxFactor} {A : Set Q.B} {j : Q.B} {d v : Q.B →₀ ℝ}
    (h : Ro Q A v = {d}) (hj : d j = 0) : Ro Q (A \ {j}) v = {d} := by
  apply Set.Subset.antisymm
  · intro g hg
    rw [← h]
    exact ⟨hg.1, fun i hi => hg.2.1 i (fun hm => hi hm.1), hg.2.2⟩
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    have hd : d ∈ Ro Q A v := by simp only [h, Set.mem_singleton_iff]
    exact ⟨hd.1, supp_drop hd.2.1 hj, hd.2.2⟩

/-- A common strict sign for the values at the base point and at another point
transports any signed inequality between those points. -/
theorem transfer_sign {a s u v : ℝ} (hu : 0 < s * u) (hv : 0 < s * v)
    (ha : 0 < a * u) : 0 < a * v := by
  rcases mul_pos_iff.mp hu with ⟨hs, hu⟩ | ⟨hs, hu⟩ <;>
    rcases mul_pos_iff.mp hv with ⟨hs', hv⟩ | ⟨hs', hv⟩ <;>
    rcases mul_pos_iff.mp ha with ⟨ha, hu'⟩ | ⟨ha, hu'⟩ <;>
    first | exact mul_pos ha hv | exact mul_pos_of_neg_of_neg ha hv | linarith

end HXDRPAux

open F1 F16 F18 HXRF RSIDE

theorem DRP.unitProof_DRP : DRP.UNIT_DRP := by
  intro _ hS Q j q
  obtain ⟨q', hq'⟩ := HXDRPAux.exists_drop Q j q
  refine ⟨q', hq', ?_⟩
  intro F A v0 hA hout
  have hA' : HRT.NSupp Q (A \ {j}) q' := by
    intro g hg
    obtain ⟨hn, hz⟩ := (hq' g).mp hg
    exact HXDRPAux.supp_drop (hA g hn) hz
  have hcomp : (HXU06.ZN Q (HXU06.Nq Q q))ᶜ ⊆ (HXU06.ZN Q (HXU06.Nq Q q'))ᶜ := by
    intro x hx
    rintro ⟨g, hg, hwall⟩
    exact hx ⟨g, ((hq' g).mp hg).1, hwall⟩
  have hout' : HRT.Out Q q' v0 := hcomp hout
  have hY : HRT.Yf Q q v0 ⊆ HRT.Yf Q q' v0 :=
    connectedComponentIn_mono _ hcomp
  have hbase := (hS.1 Q q v0 hout).2.2.1
  have hbase' : v0 ∈ SNV.Yc Q q' v0 := hY hbase
  have facet (d : Q.B →₀ ℝ) (hn : d ∈ HXU06.Nq Q q)
      (hw : ∃ v, HRT.InCl Q q v0 v ∧ HRT.Ro Q A v = {d}) (hj : d j = 0) :
      d ∈ HXU06.Nq Q q' ∧
      (∃ v, HRT.InCl Q q' v0 v ∧ HRT.Ro Q (A \ {j}) v = {d}) ∧
      ∀ a : ℝ, 0 < a * bf Q d v0 →
        ∀ y ∈ SNV.Yc Q q' v0, 0 < a * bf Q d y := by
    obtain ⟨v, hcl, hro⟩ := hw
    have hn' := (hq' d).mpr ⟨hn, hj⟩
    have hcl' : HRT.InCl Q q' v0 v := closure_mono hY hcl
    have hro' := HXDRPAux.ro_drop hro hj
    obtain ⟨s, _, hside, _⟩ := hS.2.1 Q (A \ {j}) q' v0 hA' hout' d hn' v hcl' hro'
    exact ⟨hn', ⟨v, hcl', hro'⟩, fun a ha y hy =>
      HXDRPAux.transfer_sign (hside v0 hbase') (hside y hy) ha⟩
  refine ⟨hA', hout', ?_, ?_, ?_⟩
  · intro d hd hj
    obtain ⟨hn, hw, hsign⟩ := facet d hd.1 hd.2.1 hj
    exact ⟨hn, hw, hsign _ (hd.2.2 v0 hbase)⟩
  · intro d hd hj
    obtain ⟨hn, hw, hsign⟩ := facet d hd.1 hd.2.1 hj
    refine ⟨hn, hw, ?_⟩
    have hneg := hsign (-(epsJ F)) (by
      simpa only [neg_mul, neg_pos] using hd.2.2 v0 hbase)
    intro y hy
    simpa only [neg_mul, neg_pos] using hneg y hy
  · intro x hx hj
    obtain ⟨hp, hs, hn, v, hv, hwall⟩ := hx
    exact ⟨hp, HXDRPAux.supp_drop hs hj, fun h => hn ((hq' x).mp h).1,
      v, hY hv, hwall⟩

namespace TRM

def UNIT_TRM : Prop := HRT.ROT_A → HRT.TRM_A

end TRM

namespace HXTRMAux

open F1 F16 F18 HXRF RSIDE HRT

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl) (A : Set Q.B)

open Classical in
lemma rotation_coord (x : Q.B →₀ ℝ) (i : Q.B) :
    cA Q F A x i = x i - (if i ∈ A ∧ InJ Q F i then 2 * bf Q (simpleRoot i) x else 0) := by
  classical
  simp [cA, simpleRoot, Finsupp.single_apply, smul_eq_mul]

lemma rotation_sum {ι : Type*} [Fintype ι] (v : ι → Q.B →₀ ℝ) :
    cA Q F A (∑ t, v t) = ∑ t, cA Q F A (v t) := by
  classical
  ext i
  by_cases h : i ∈ A ∧ InJ Q F i <;>
    simp [rotation_coord, Finsupp.finsetSum_apply, h, bf, map_sum,
      Finset.sum_sub_distrib, Finset.mul_sum]

lemma fixed_zero (rot : ROT_A) (x : Q.B →₀ ℝ) (hs : Supp Q A x)
    (hfix : cA Q (flip F) A (cA Q F A x) = x) : x = 0 := by
  classical
  have hinv := (rot Q (flip F) A).2.2.2.2.2.1
  have he : cA Q F A x = cA Q (flip F) A x := by
    calc
      _ = cA Q (flip F) A (cA Q (flip F) A (cA Q F A x)) := (hinv _).symm
      _ = _ := by rw [hfix]
  have hperp (i : Q.B) (hi : i ∈ A) : bf Q (simpleRoot i) x = 0 := by
    have hc := DFunLike.congr_fun he i
    have hcomp := (rot Q F A).2.1 i
    by_cases hj : InJ Q F i <;>
      simp [rotation_coord, hi, hcomp, hj] at hc <;> linarith
  have hexp : ∑ i, x i • (simpleRoot i : Q.B →₀ ℝ) = x :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr _
  have hself : bf Q x x = 0 := by
    calc
      bf Q x x = bf Q (∑ i, x i • simpleRoot i) x :=
        congrArg (fun y => bf Q y x) hexp.symm
      _ = ∑ i, x i * bf Q (simpleRoot i) x := by
        simp [bf, map_sum, LinearMap.sum_apply]
      _ = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hi : i ∈ A
        · rw [hperp i hi, mul_zero]
        · rw [hs i hi, zero_mul]
  by_contra hn
  exact (F16.Glue.geometricForm_pos Q.cs x hn).ne' hself

def neverHits (F : F16.Refl) : Set (Q.B →₀ ℝ) :=
  {x | IsPosRoot Q x ∧ Supp Q A x ∧ ¬ ∃ n, Hit Q A n F x}

lemma rotate_neverHits (rot : ROT_A) {x : Q.B →₀ ℝ} (hx : x ∈ neverHits Q A F) :
    cA Q F A x ∈ neverHits Q A (flip F) := by
  obtain ⟨hp, hs, hn⟩ := hx
  obtain ⟨_, _, _, _, hsupport, _, _, hroot⟩ := rot Q F A
  refine ⟨(hroot x hp hs (fun hj => hn ⟨0, hj⟩)).1, hsupport x hs, ?_⟩
  rintro ⟨n, hh⟩
  exact hn ⟨n+1, hh⟩

lemma termination (rot : ROT_A) (d : Q.B →₀ ℝ) (hd : IsPosRoot Q d)
    (hs : Supp Q A d) : ∃ n, Hit Q A n F d := by
  classical
  by_contra hn
  let S := neverHits Q A F
  have hfin : S.Finite := (F70.Ncp.roots_finite Q.cs).subset (fun _ hx => hx.1.1)
  let : Fintype S := hfin.fintype
  let a := cA Q F A
  let b := cA Q (flip F) A
  let f (u : S) : S := ⟨b (a u), by
    have hh := rotate_neverHits Q (flip F) A rot (rotate_neverHits Q F A rot u.property)
    simpa only [show flip (flip F) = F by cases F <;> rfl] using hh⟩
  have ha : Function.Injective a :=
    (show Function.LeftInverse a a from (rot Q F A).2.2.2.2.2.1).injective
  have hb : Function.Injective b :=
    (show Function.LeftInverse b b from (rot Q (flip F) A).2.2.2.2.2.1).injective
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (ha (hb (congrArg Subtype.val h)))
  let e : S ≃ S := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  let s : Q.B →₀ ℝ := ∑ u : S, u.val
  have hsum : b (a s) = s := by
    change cA Q (flip F) A (cA Q F A (∑ u : S, u.val)) = ∑ u : S, u.val
    rw [rotation_sum, rotation_sum]
    exact e.sum_comp (fun u : S => u.val)
  have hss : Supp Q A s := by
    intro i hi
    change (∑ u : S, u.val) i = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun u _ => u.property.2.1 i hi
  have hz := fixed_zero Q F A rot s hss hsum
  obtain ⟨i, hi⟩ := HXWALAux.pos_coord Q hd
  let u₀ : S := ⟨d, hd, hs, hn⟩
  have hle : u₀.val i ≤ ∑ u : S, u.val i :=
    Finset.single_le_sum (fun (u : S) _ => u.property.1.2 i) (Finset.mem_univ u₀)
  have hsi := DFunLike.congr_fun hz i
  change (∑ u : S, u.val) i = 0 at hsi
  rw [Finsupp.finsetSum_apply] at hsi
  exact hi.not_ge (show d i ≤ 0 from hsi ▸ hle)

end HXTRMAux

theorem TRM.unitProof_TRM : TRM.UNIT_TRM := by
  intro rot Q F A d hd hs
  exact HXTRMAux.termination Q F A rot d hd hs

namespace HHS

def UNIT_HHS : Prop := DEFM.DEFM_A → DEFM.DEFM_B → HRT.WBA_ALL → HRT.SGN_ALL → HRT.HMV_A → HRT.ROT_A → HRT.ROT_C → HRT.DRP_A → HRT.TRM_A → HRT.HHS_A

end HHS

namespace HXHHSAux

open F1 F16 F18 HXRF RSIDE HRT

open Filter HXU06

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable {Q : CoxFactor} {F : F16.Refl} {A : Set Q.B} {q v0 d x v : Q.B →₀ ℝ}

private theorem nearby {P : (Q.B → ℝ) → Prop} (hv : InCl Q q v0 v)
    (hp : ∀ᶠ z in nhds ⇑v, P z) : ∃ y ∈ SNV.Yc Q q v0, P ⇑y := by
  have hf : ∃ᶠ z in nhds ⇑v, z ∈ Yf Q q v0 := mem_closure_iff_frequently.mp hv
  obtain ⟨z, hz, hpz⟩ := (hf.and_eventually hp).exists
  let y := (U06dAux.toPi Q).symm z
  have he : ⇑y = z := (U06dAux.toPi Q).apply_symm_apply _
  exact ⟨y, show ⇑y ∈ Yf Q q v0 by rwa [he], he.symm ▸ hpz⟩

private theorem signedContinuous (j : Q.B) :
    Continuous (fun z => epsJ F * rootForm Q (simpleRoot j) z) :=
  continuous_const.mul (rootForm Q (simpleRoot j)).continuous_of_finiteDimensional

private theorem nearNegative (hv : InCl Q q v0 v) {j : Q.B}
    (hn : epsJ F * bf Q (simpleRoot j) v < 0) :
    ∃ y ∈ SNV.Yc Q q v0, epsJ F * bf Q (simpleRoot j) y < 0 := by
  have hp := (isOpen_lt (signedContinuous (F := F) j) continuous_const).mem_nhds
    (show epsJ F * rootForm Q (simpleRoot j) ⇑v < 0 by rwa [HXREAAux.eval_coe])
  obtain ⟨y, hy, h⟩ := nearby hv (P := fun z => epsJ F * rootForm Q (simpleRoot j) z < 0) hp
  exact ⟨y, hy, by rwa [HXREAAux.eval_coe] at h⟩

private theorem nearPositive (hv : InCl Q q v0 v)
    (hp : ∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) v) :
    ∃ y ∈ SNV.Yc Q q v0, ∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) y := by
  have h : ∀ᶠ z in nhds ⇑v, ∀ j ∈ A, InJ Q F j → 0 < epsJ F * rootForm Q (simpleRoot j) z := by
    apply (Filter.eventually_all_finite (Set.toFinite A)).mpr
    intro j hj
    by_cases hJ : InJ Q F j
    · have hpos : 0 < epsJ F * rootForm Q (simpleRoot j) ⇑v := by
        rw [HXREAAux.eval_coe]
        exact hp j hj hJ
      have he : ∀ᶠ z in nhds ⇑v, 0 < epsJ F * rootForm Q (simpleRoot j) z :=
        (isOpen_lt continuous_const (signedContinuous (F := F) j)).mem_nhds hpos
      exact he.mono fun _ hz _ => hz
    · exact .of_forall fun _ hJ' => (hJ hJ').elim
  obtain ⟨y, hy, hpy⟩ := nearby hv h
  exact ⟨y, hy, fun j hj hJ => by simpa only [HXREAAux.eval_coe] using hpy j hj hJ⟩

private theorem negativeOfWall (hopen : IsOpen (Yf Q q v0)) (hv : v ∈ SNV.Yc Q q v0)
    {j : Q.B} (hz : bf Q (simpleRoot j) v = 0) :
    ∃ y ∈ SNV.Yc Q q v0, epsJ F * bf Q (simpleRoot j) y < 0 := by
  let a : Q.B →₀ ℝ := simpleRoot j
  let p (t : ℝ) := v + (-epsJ F * t) • a
  have hc : Continuous (fun t : ℝ => (⇑(p t) : Q.B → ℝ)) := by
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => v i + (-epsJ F * t) * a i)
    fun_prop
  have h0 : ⇑(p 0) ∈ Yf Q q v0 := by simpa [p] using (show ⇑v ∈ Yf Q q v0 from hv)
  have hU : ∀ᶠ t in nhds (0 : ℝ), ⇑(p t) ∈ Yf Q q v0 := (hopen.preimage hc).mem_nhds h0
  have hU' := hU.filter_mono (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ _)
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hyt⟩ := (hpos.and hU').exists
  refine ⟨p t, hyt, ?_⟩
  have ha : bf Q a a = 1 := F8.Roots.form_self_of_mem_roots Q.cs (U09pAux.simple_positive Q j).1
  change epsJ F * bf Q a (v + (-epsJ F * t) • a) < 0
  have e : bf Q a (v + (-epsJ F * t) • a) = bf Q a v + (-epsJ F * t) * bf Q a a := by
    simp [bf]
  rw [e, show bf Q a v = 0 from hz, ha]
  cases F <;> simpa [epsJ] using ht

private theorem rightSimple (hB : DEFM.DEFM_B) (hw : WBA_D) (hs : SGN_ALL)
    (hout : Out Q q v0) (hd : d ∈ NP Q F A q v0)
    {j : Q.B} (hj : InJ Q F j)
    (hx : simpleRoot j ∈ NM Q F A q v0 ∪ PY Q A q v0) :
    DIMC.EF Q F d (simpleRoot j) ≤ 0 := by
  have hn : ∃ y ∈ SNV.Yc Q q v0, epsJ F * bf Q (simpleRoot j) y < 0 := by
    rcases hx with hm | hp
    · have h0 := (hs.1 Q q v0 hout).2.2.1
      exact ⟨v0, h0, hm.2.2 v0 h0⟩
    · obtain ⟨v, hv, hsigma⟩ := hp.2.2.2
      exact negativeOfWall (hs.1 Q q v0 hout).1 hv ((hw Q).1 _ _ hp.1 hsigma)
  have hz := hs.2.2.2 Q F q v0 hout j hj hn d hd.1.1 hd.2.2
  rw [((hB Q F j d).2 hj).1, hz]
  norm_num

private theorem leftSimple (hB : DEFM.DEFM_B) {j : Q.B} (hj : InJ Q F j)
    (hx : IsPosRoot Q x) (hxs : Supp Q A x) (hn : ¬ AJ Q F A x) :
    DIMC.EF Q F (simpleRoot j) x ≤ 0 := by
  classical
  have hpos : IsNonneg (grp Q (DIMC.cJ Q F) x) := by
    by_contra h
    obtain ⟨k, hcol, hk⟩ := U09b2Aux.colour_cross Q (jcol F) x hx h
    have hkA : k ∈ A := by
      by_contra hnot
      have hz := hxs k hnot
      simp [hk, simpleRoot] at hz
    exact hn ⟨k, hkA, (HXSLCAux.inJ_col Q F k).2 hcol, hk⟩
  rw [((hB Q F j x).2 hj).2]
  linarith [hpos j]

private theorem wallWitness (hw : WBA_ALL) (hs : SGN_A) (hout : Out Q q v0)
    (hx : x ∈ NM Q F A q v0 ∪ PY Q A q v0) :
    ∃ v, InCl Q q v0 v ∧ Ro Q A v = {x} ∧
      (x ∈ NM Q F A q v0 ∨ x ∈ PY Q A q v0 ∧ v ∈ SNV.Yc Q q v0) := by
  rcases hx with hm | hp
  · obtain ⟨v, hv, hr⟩ := hm.2.1
    exact ⟨v, hv, hr, Or.inl hm⟩
  · obtain ⟨u, hu, hwall⟩ := hp.2.2.2
    obtain ⟨v, hv, hvx, hgen⟩ := hw.2.2.1 Q x u hp.1 hwall (Yf Q q v0)
      ((hs Q q v0 hout).1.mem_nhds hu)
    refine ⟨v, subset_closure hv, ?_, Or.inr ⟨hp, hv⟩⟩
    ext g
    constructor
    · intro hg
      exact hgen g hg.1 ((hw.2.2.2.1 Q).1 g v hg.1 hg.2.2)
    · rintro (rfl : g = x)
      exact ⟨hp.1, hp.2.1, hvx⟩

private theorem signNonzero (hw : WBA_D) (hr : Ro Q A v = {x}) (hn : ¬ AJ Q F A x)
    {j : Q.B} (hj : j ∈ A) (hJ : InJ Q F j) :
    epsJ F * bf Q (simpleRoot j) v ≠ 0 := by
  classical
  apply mul_ne_zero (by cases F <;> norm_num [epsJ])
  intro hz
  have hsup : Supp Q A (simpleRoot j) := by
    intro i hi
    have hij : j ≠ i := fun h => hi (h ▸ hj)
    simp [simpleRoot, hij]
  have hm : simpleRoot j ∈ Ro Q A v := ⟨U09pAux.simple_positive Q j, hsup, (hw Q).2 j v hz⟩
  rw [hr] at hm
  exact hn ⟨j, hj, hJ, (Set.mem_singleton_iff.mp hm).symm⟩

private abbrev AtHit (Q : CoxFactor) (A : Set Q.B) (n : ℕ) : Prop :=
  ∀ (F : F16.Refl) (q v0 d x : Q.B →₀ ℝ), NSupp Q A q → Out Q q v0 →
    d ∈ NP Q F A q v0 → x ∈ NM Q F A q v0 ∪ PY Q A q v0 → Hit Q A n F d →
      DIMC.EF Q F d x ≤ 0

private theorem atHit (hB : DEFM.DEFM_B) (hw : WBA_ALL) (hs : SGN_ALL)
    (hmv : HMV_A) (hr : ROT_A) (hrot : ROT_C) (hdrop : DRP_A) (hterm : TRM_A)
    (Q : CoxFactor) : ∀ k (A : Set Q.B), A.ncard = k → ∀ n, AtHit Q A n := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k smaller =>
    intro A hcard n
    induction n using Nat.strong_induction_on with
    | h n earlier =>
      intro F q v0 d x hN hout hd hx hit
      by_cases hxsimp : AJ Q F A x
      · obtain ⟨j, _, hj, rfl⟩ := hxsimp
        exact rightSimple hB hw.2.2.2.1 hs hout hd hj hx
      obtain ⟨v, hv, hro, hkind⟩ := wallWitness hw hs.1 hout hx
      have hxv : x ∈ Ro Q A v := by rw [hro]; exact Set.mem_singleton x
      by_cases hdsimp : AJ Q F A d
      · obtain ⟨j, _, hj, rfl⟩ := hdsimp
        exact leftSimple hB hj hxv.1 hxv.2.1 hxsimp
      by_cases hneg : ∃ j ∈ A, InJ Q F j ∧ epsJ F * bf Q (simpleRoot j) v < 0
      · obtain ⟨j, hj, hjJ, hjv⟩ := hneg
        have hxj := hw.1 Q F j v hjJ hjv x hxv.1 hxv.2.2
        have hdj := hs.2.2.2 Q F q v0 hout j hjJ (nearNegative hv hjv) d hd.1.1 hd.2.2
        obtain ⟨q', _, hdrops⟩ := hdrop Q j q
        obtain ⟨hN', hout', hnp, hnm, hpy⟩ := hdrops F A v0 hN hout
        have hd' := hnp d hd hdj
        have hx' : x ∈ NM Q F (A \ {j}) q' v0 ∪ PY Q (A \ {j}) q' v0 := by
          rcases hx with hh | hh
          · exact Or.inl (hnm x hh hxj)
          · exact Or.inr (hpy x hh hxj)
        obtain ⟨m, hm⟩ := hterm Q F (A \ {j}) d hd'.1.1 (hN' d hd'.1)
        have hlt : (A \ {j}).ncard < k := by
          rw [← hcard]
          exact Set.ncard_lt_ncard
            ⟨Set.sdiff_subset, fun h => (h hj).2 (Set.mem_singleton j)⟩ (Set.toFinite A)
        exact smaller _ hlt _ rfl m F q' v0 d x hN' hout' hd' hx' hm
      · have hpos (j : Q.B) (hj : j ∈ A) (hjJ : InJ Q F j) :
            0 < epsJ F * bf Q (simpleRoot j) v := by
          exact lt_of_le_of_ne (le_of_not_gt fun hn => hneg ⟨j, hj, hjJ, hn⟩)
            (signNonzero hw.2.2.2.1 hro hxsimp hj hjJ).symm
        obtain ⟨y0, hy0, hpos0⟩ := nearPositive hv hpos
        obtain ⟨u, hu, hru, hpu⟩ := hmv Q F A q v0 hN hout d hd
          (fun j hj hjJ _ => ⟨y0, hy0, hpos0 j hj hjJ⟩)
        obtain ⟨q1, hN1, _, hout1, _, hnp, hnm, hpy⟩ :=
          hrot Q F A q v0 hN hout y0 hy0 hpos0
        have hd1 := hnp d hd ⟨u, hu, hru, fun j hj hjJ =>
          hpu j hj hjJ (fun e => hdsimp ⟨j, hj, hjJ, e.symm⟩)⟩
        have hx1 : cA Q F A x ∈ NM Q (flip F) A q1 (-cA Q F A y0) ∪
            PY Q A q1 (-cA Q F A y0) := by
          rcases hkind with h | ⟨h, hy⟩
          · exact Or.inl (hnm x h ⟨v, hv, hro, hpos⟩)
          · exact Or.inr (hpy x h hxsimp ⟨v, hy, hxv.2.2, hpos⟩)
        cases n with
        | zero => exact (hdsimp hit).elim
        | succ m =>
          have h := earlier m (Nat.lt_succ_self _) (flip F) q1 (-cA Q F A y0)
            (cA Q F A d) (cA Q F A x) hN1 hout1 hd1 hx1 hit
          rw [(hr Q F A).2.2.1, (hr Q F A).2.2.2.1 x d hxv.2.1 (hN d hd.1)] at h
          exact h

end HXHHSAux

theorem HHS.unitProof_HHS : HHS.UNIT_HHS := by
  intro _ hB hw hs hmv hr hrot hdrop hterm Q F A q v0 hN hout d hd x hx
  obtain ⟨n, hit⟩ := hterm Q F A d hd.1.1 (hN d hd.1)
  exact HXHHSAux.atHit hB hw hs hmv hr hrot hdrop hterm Q A.ncard A rfl n F q v0 d x
    hN hout hd hx hit

namespace HEQ

def UNIT_HEQ : Prop := DEFM.DEFM_A → DEFM.DEFM_B → HRT.WBA_ALL → HRT.SGN_ALL → HRT.HMV_A → HRT.ROT_A → HRT.ROT_B → HRT.ROT_C → HRT.DRP_A → HRT.TRM_A → HRT.HHS_A → HRT.HEQ_A

end HEQ

namespace HXHEQAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06 Filter

open scoped Topology BigOperators

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

private theorem simple_supp {A : Set Q.B} {j : Q.B} (hj : j ∈ A) :
    Supp Q A (simpleRoot j) := by
  intro i hi
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [simpleRoot, h]

private theorem mem_own_wall {A : Set Q.B} {v g : Q.B →₀ ℝ}
    (h : Ro Q A v = {g}) : ⇑v ∈ SigmaT Q g := by
  have hm : g ∈ Ro Q A v := h.symm ▸ Set.mem_singleton g
  exact hm.2.2

private theorem approx_point {q v0 v : Q.B →₀ ℝ} (hv : InCl Q q v0 v)
    {p : (Q.B → ℝ) → Prop} (hp : ∀ᶠ x in 𝓝 (⇑v : Q.B → ℝ), p x) :
    ∃ y ∈ SNV.Yc Q q v0, p ⇑y := by
  have hf : ∃ᶠ x in 𝓝 (⇑v : Q.B → ℝ), x ∈ Yf Q q v0 :=
    mem_closure_iff_frequently.mp hv
  obtain ⟨x, hx, hpx⟩ := (hf.and_eventually hp).exists
  obtain ⟨y, rfl⟩ := (U06dAux.toPi Q).surjective x
  exact ⟨y, hx, hpx⟩

private theorem near_signs (F : F16.Refl) (P : Q.B → Prop) (v : Q.B →₀ ℝ)
    (h : ∀ j, P j → 0 < epsJ F * bf Q (simpleRoot j) v) :
    ∀ᶠ x in 𝓝 (⇑v : Q.B → ℝ), ∀ j, P j → 0 < epsJ F * rootForm Q (simpleRoot j) x := by
  apply Filter.eventually_all.mpr
  intro j
  by_cases hj : P j
  · have c : Continuous (fun x => epsJ F * rootForm Q (simpleRoot j) x) :=
      continuous_const.mul (U06sAux.auxRootForm Q (simpleRoot j)).continuous
    have hv : 0 < epsJ F * rootForm Q (simpleRoot j) ⇑v := by
      simpa only [HXREAAux.eval_coe] using h j hj
    filter_upwards [continuousAt_const.eventually_lt c.continuousAt hv] with x hx
    exact fun _ => hx
  · exact Eventually.of_forall fun _ hP => (hj hP).elim

private theorem rotate_simple (ha : DEFM.DEFM_A) (hb : DEFM.DEFM_B)
    (F : F16.Refl) (A : Set Q.B) {j : Q.B} (hj : j ∈ A) (hjF : InJ Q F j) :
    cA Q F A (simpleRoot j) = -simpleRoot j := by
  classical
  have horth (i : Q.B) (hi : InJ Q F i) (hne : i ≠ j) :
      bf Q (simpleRoot i) (simpleRoot j) = 0 := by
    have h := (ha Q F).2.2.2 (simpleRoot i) (simpleRoot j)
    rw [((hb Q F j _).2 hjF).1, ((hb Q F i _).2 hi).1] at h
    simpa [simpleRoot, hne, Ne.symm hne] using h.symm
  have hself : bf Q (simpleRoot j) (simpleRoot j) = 1 :=
    F8.Roots.form_self_of_mem_roots Q.cs (F16.Glue.simpleRoot_mem_roots Q.cs j)
  unfold cA
  rw [Finset.sum_eq_single j]
  · rw [hself]
    module
  · intro i hi hij
    simp [horth i (Finset.mem_filter.mp hi).2.2 hij]
  · simp [hj, hjF]

private theorem rotate_neg (F : F16.Refl) (A : Set Q.B) (v : Q.B →₀ ℝ) :
    cA Q F A (-v) = -cA Q F A v := by
  classical
  have hn (j : Q.B) : bf Q (simpleRoot j) (-v) = -bf Q (simpleRoot j) v :=
    map_neg (gf Q (simpleRoot j)) v
  simp only [cA, hn, mul_neg, neg_smul, Finset.sum_neg_distrib]
  abel

private theorem simple_pair_rotate (ha : DEFM.DEFM_A) (hb : DEFM.DEFM_B) (hr : ROT_A)
    (F : F16.Refl) (A : Set Q.B) {j : Q.B} (hj : j ∈ A) (hjF : InJ Q F j) (v : Q.B →₀ ℝ) :
    bf Q (simpleRoot j) (-cA Q F A v) = bf Q (simpleRoot j) v := by
  have h := (hr Q F A).2.2.2.2.2.2.1 (simpleRoot j) v
  rw [rotate_simple Q ha hb F A hj hjF] at h
  change gf Q (simpleRoot j) (-(cA Q F A v)) = _
  rw [map_neg]
  change gf Q (-simpleRoot j) (cA Q F A v) = _ at h
  simpa only [map_neg, LinearMap.neg_apply] using h

open Classical in
private noncomputable def rotatePoint (F : F16.Refl) (A : Set Q.B) (x : Q.B → ℝ) (i : Q.B) : ℝ :=
  -(x i - ∑ j ∈ Finset.univ.filter (fun j => j ∈ A ∧ InJ Q F j),
    (2 * rootForm Q (simpleRoot j) x) * (simpleRoot j : Q.B →₀ ℝ) i)

private theorem continuous_rotatePoint (F : F16.Refl) (A : Set Q.B) :
    Continuous (rotatePoint Q F A) := by
  classical
  have c (j : Q.B) : Continuous (fun x => rootForm Q (simpleRoot j) x) :=
    (U06sAux.auxRootForm Q (simpleRoot j)).continuous
  unfold rotatePoint
  fun_prop

private theorem rotatePoint_coe (F : F16.Refl) (A : Set Q.B) (v : Q.B →₀ ℝ) :
    rotatePoint Q F A ⇑v = ⇑(-cA Q F A v) := by
  classical
  funext i
  simp [rotatePoint, cA, HXREAAux.eval_coe]

private theorem rotated_closure (F : F16.Refl) (A : Set Q.B) (q v0 q1 v1 u d : Q.B →₀ ℝ)
    (hu : InCl Q q v0 u)
    (hus : ∀ j ∈ A, InJ Q F j → simpleRoot j ≠ d → 0 < epsJ F * bf Q (simpleRoot j) u)
    (hd : d ∈ NP Q F A q v0)
    (hm : ∀ y ∈ SNV.Yc Q q v0, (∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) y) →
      -cA Q F A y ∈ SNV.Yc Q q1 v1) : InCl Q q1 v1 (-cA Q F A u) := by
  apply mem_closure_iff.mpr
  intro U hU huU
  have e := near_signs Q F (fun j => j ∈ A ∧ InJ Q F j ∧ simpleRoot j ≠ d) u
    (fun j hj => hus j hj.1 hj.2.1 hj.2.2)
  have eu : rotatePoint Q F A ⇑u ∈ U := by rwa [rotatePoint_coe]
  have pre : ∀ᶠ x in 𝓝 (⇑u : Q.B → ℝ), rotatePoint Q F A x ∈ U :=
    (hU.preimage (continuous_rotatePoint Q F A)).mem_nhds eu
  obtain ⟨y, hy, hyU, hys⟩ := approx_point Q hu (pre.and e)
  refine ⟨⇑(-cA Q F A y), ?_, hm y hy ?_⟩
  · rwa [← rotatePoint_coe]
  · intro j hj hjF
    by_cases he : simpleRoot j = d
    · rw [he]
      exact hd.2.2 y hy
    · simpa only [HXREAAux.eval_coe] using hys j ⟨hj, hjF, he⟩

private theorem simple_after_rotation (ha : DEFM.DEFM_A) (hb : DEFM.DEFM_B)
    (hw : WBA_D) (hs : SGN_A) (hr : ROT_A) (hrw : ROT_B) (hhs : HHS_A)
    (F : F16.Refl) (A : Set Q.B) (q v0 q1 v1 u g : Q.B →₀ ℝ) (k : Q.B)
    (hk : k ∈ A) (hkF : InJ Q F k) (hd : simpleRoot k ∈ NP Q F A q v0)
    (hgs : Supp Q A g) (hgc : cA Q F A g ∈ NM Q (flip F) A q1 v1)
    (hs1 : NSupp Q A q1) (ho1 : Out Q q1 v1)
    (hpair : ∀ h ∈ roots Q.cs, Supp Q A h → bf Q h q1 = bf Q (cA Q F A h) q)
    (hu : InCl Q q v0 u) (hRo : Ro Q A u = {simpleRoot k})
    (hside : ∀ j ∈ A, InJ Q F j → simpleRoot j ≠ simpleRoot k →
      0 < epsJ F * bf Q (simpleRoot j) u)
    (hmap : ∀ y ∈ SNV.Yc Q q v0, (∀ j ∈ A, InJ Q F j → 0 < epsJ F * bf Q (simpleRoot j) y) →
      -cA Q F A y ∈ SNV.Yc Q q1 v1) : 0 ≤ DIMC.EF Q F (simpleRoot k) g := by
  obtain ⟨heps, _, _, hform, hsup, hinv, _, hroot⟩ := hr Q F A
  have hks := simple_supp Q hk
  have hkp : IsPosRoot Q (simpleRoot k) := hd.1.1
  have hk0 := (hw Q).1 _ u hkp (mem_own_wall Q hRo)
  have hsign (j : Q.B) (hj : j ∈ A) (hjF : InJ Q F j) :
      0 ≤ epsJ F * bf Q (simpleRoot j) (-cA Q F A u) := by
    rw [simple_pair_rotate Q ha hb hr F A hj hjF]
    by_cases he : simpleRoot j = simpleRoot k
    · rw [he, hk0, mul_zero]
    · exact (hside j hj hjF he).le
  have hnq : simpleRoot k ∉ Nq Q q1 := by
    intro hm
    have hone : bf Q (simpleRoot k) q1 < 0 := hm.2
    have horig : bf Q (simpleRoot k) q < 0 := hd.1.2
    have he := hpair _ hkp.1 hks
    rw [rotate_simple Q ha hb F A hk hkF] at he
    change _ = gf Q (-simpleRoot k) q at he
    rw [map_neg, LinearMap.neg_apply] at he
    change bf Q (simpleRoot k) q1 = -bf Q (simpleRoot k) q at he
    linarith
  have hout : Out Q q1 (-cA Q F A u) := by
    rintro ⟨h, hh, hhwall⟩
    have hhp : IsPosRoot Q h := hh.1
    have hhsup := hs1 h hh
    by_cases hj : AJ Q F A h
    · obtain ⟨j, hjA, hjF, rfl⟩ := hj
      by_cases he : simpleRoot j = simpleRoot k
      · exact hnq (he ▸ hh)
      · have hz := (hw Q).1 _ _ hhp hhwall
        rw [simple_pair_rotate Q ha hb hr F A hjA hjF] at hz
        have hstrict := hside j hjA hjF he
        simp [hz] at hstrict
    · have hback := hrw Q F A _ h hsign hhp hhsup hj hhwall
      rw [rotate_neg, neg_neg, hinv] at hback
      obtain ⟨hp, hnot⟩ := hroot h hhp hhsup hj
      have hm : cA Q F A h ∈ Ro Q A u := ⟨hp, hsup h hhsup, hback⟩
      rw [hRo, Set.mem_singleton_iff] at hm
      exact hnot ⟨k, hk, hkF, hm⟩
  have hcl := rotated_closure Q F A q v0 q1 v1 u _ hu hside hd hmap
  have hmem := (hs Q q1 v1 ho1).2.2.2.2 _ hcl hout
  have hpy : simpleRoot k ∈ PY Q A q1 v1 := by
    refine ⟨hkp, hks, hnq, _, hmem, (hw Q).2 k _ ?_⟩
    rwa [simple_pair_rotate Q ha hb hr F A hk hkF]
  have hcg : cA Q F A g ∈ NP Q F A q1 v1 := by
    refine ⟨hgc.1, hgc.2.1, ?_⟩
    intro y hy
    have hl := hgc.2.2 y hy
    rwa [heps, neg_mul, neg_lt_zero] at hl
  have hl := hhs Q F A q1 v1 hs1 ho1 _ hcg _ (Or.inr hpy)
  have hf := hform g (simpleRoot k) hgs hks
  rw [rotate_simple Q ha hb F A hk hkF] at hf
  have hn := ((ha Q F).2.2.1 (-1) (cA Q F A g) (simpleRoot k)).2
  simp only [neg_one_smul, neg_one_mul] at hn
  linarith

private theorem nonnegative (ha : DEFM.DEFM_A) (hb : DEFM.DEFM_B) (hw : WBA_ALL)
    (hs : SGN_ALL) (hmv : HMV_A) (hr : ROT_A) (hrw : ROT_B) (hrc : ROT_C)
    (hdr : DRP_A) (ht : TRM_A) (hhs : HHS_A) :
    ∀ (m n : ℕ) (F : F16.Refl) (A : Set Q.B) (q v0 d g : Q.B →₀ ℝ),
      A.ncard = m → Hit Q A n F d → NSupp Q A q → Out Q q v0 →
      d ∈ NP Q F A q v0 → g ∈ NM Q F A q v0 → 0 ≤ DIMC.EF Q F d g := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m smaller =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n earlier =>
      intro F A q v0 d g hcard hhit hsup hout hd hg
      have hdp : IsPosRoot Q d := hd.1.1
      have hgp : IsPosRoot Q g := hg.1.1
      have hds := hsup d hd.1
      have hgs := hsup g hg.1
      by_cases hgj : AJ Q F A g
      · obtain ⟨j, _, hjF, rfl⟩ := hgj
        rw [((hb Q F j d).2 hjF).1]
        exact div_nonneg (hdp.2 j) (by norm_num)
      obtain ⟨v, hv, hRo⟩ := hg.2.1
      have w4 : WBA_D := hw.2.2.2.1
      by_cases hnegative : ∃ j ∈ A, InJ Q F j ∧ epsJ F * bf Q (simpleRoot j) v < 0
      · obtain ⟨j, hj, hjF, hjneg⟩ := hnegative
        have hgj0 := hw.1 Q F j v hjF hjneg g hgp (mem_own_wall Q hRo)
        have c : Continuous (fun x => epsJ F * rootForm Q (simpleRoot j) x) :=
          continuous_const.mul (U06sAux.auxRootForm Q (simpleRoot j)).continuous
        have hneg : epsJ F * rootForm Q (simpleRoot j) ⇑v < 0 := by
          simpa only [HXREAAux.eval_coe] using hjneg
        obtain ⟨y, hy, hyneg⟩ := approx_point Q hv
          (c.continuousAt.eventually_lt continuousAt_const hneg)
        have hdj0 := hs.2.2.2 Q F q v0 hout j hjF
          ⟨y, hy, by simpa only [HXREAAux.eval_coe] using hyneg⟩ d hdp hd.2.2
        obtain ⟨q', _, drop⟩ := hdr Q j q
        obtain ⟨hs', ho', hp', hm', _⟩ := drop F A v0 hsup hout
        have hd' := hp' d hd hdj0
        have hg' := hm' g hg hgj0
        have hlt : (A \ {j}).ncard < A.ncard := by
          exact Set.ncard_lt_ncard
            ⟨Set.sdiff_subset, fun h => (h hj).2 (Set.mem_singleton j)⟩ (Set.toFinite A)
        obtain ⟨n', hit'⟩ := ht Q F (A \ {j}) d hdp (hs' d hd'.1)
        exact smaller _ (hcard ▸ hlt) n' F (A \ {j}) q' v0 d g rfl hit' hs' ho' hd' hg'
      have hpos (j : Q.B) (hj : j ∈ A) (hjF : InJ Q F j) :
          0 < epsJ F * bf Q (simpleRoot j) v := by
        have hne : bf Q (simpleRoot j) v ≠ 0 := by
          intro hz
          have hp : IsPosRoot Q (simpleRoot j) := U09pAux.simple_positive Q j
          have hmem : simpleRoot j ∈ Ro Q A v :=
            ⟨hp, simple_supp Q hj, (w4 Q).2 j v hz⟩
          rw [hRo, Set.mem_singleton_iff] at hmem
          exact hgj ⟨j, hj, hjF, hmem.symm⟩
        have hn : ¬ epsJ F * bf Q (simpleRoot j) v < 0 :=
          fun h => hnegative ⟨j, hj, hjF, h⟩
        have he : epsJ F ≠ 0 := by cases F <;> norm_num [epsJ]
        exact lt_of_le_of_ne (le_of_not_gt hn) (mul_ne_zero he hne).symm
      obtain ⟨y0, hy0, hy0sign⟩ := approx_point Q hv
        (near_signs Q F (fun j => j ∈ A ∧ InJ Q F j) v (fun j hj => hpos j hj.1 hj.2))
      have hypos (j : Q.B) (hj : j ∈ A) (hjF : InJ Q F j) :
          0 < epsJ F * bf Q (simpleRoot j) y0 := by
        simpa only [HXREAAux.eval_coe] using hy0sign j ⟨hj, hjF⟩
      obtain ⟨u, hu, huRo, hus⟩ := hmv Q F A q v0 hsup hout d hd
        (fun j hj hjF _ => ⟨y0, hy0, hypos j hj hjF⟩)
      obtain ⟨q1, hs1, hp1, ho1, hmap, hplus, hminus, _⟩ :=
        hrc Q F A q v0 hsup hout y0 hy0 hypos
      have hgc := hminus g hg ⟨v, hv, hRo, hpos⟩
      by_cases hdj : AJ Q F A d
      · obtain ⟨k, hk, hkF, rfl⟩ := hdj
        exact simple_after_rotation Q ha hb w4 hs.1 hr hrw hhs F A q v0 q1 _ u g k
          hk hkF hd hgs hgc hs1 ho1 hp1 hu huRo hus hmap
      · have hdc := hplus d hd ⟨u, hu, huRo, fun j hj hjF =>
            hus j hj hjF (fun he => hdj ⟨j, hj, hjF, he.symm⟩)⟩
        cases n with
        | zero => exact (hdj hhit).elim
        | succ l =>
          have hrec := earlier l (Nat.lt_succ_self l) (flip F) A q1 _ _ _ hcard hhit
            hs1 ho1 hdc hgc
          obtain ⟨_, _, hflip, hform, _⟩ := hr Q F A
          rwa [hflip, hform g d hgs hds] at hrec

end HXHEQAux

theorem HEQ.unitProof_HEQ : HEQ.UNIT_HEQ := by
  intro ha hb hw hs hmv hr hrw hrc hdr ht hhs Q F A q v0 hsup hout d hd g hg
  obtain ⟨n, hit⟩ := ht Q F A d hd.1.1 (hsup d hd.1)
  exact le_antisymm (hhs Q F A q v0 hsup hout d hd g (Or.inl hg))
    (HXHEQAux.nonnegative Q ha hb hw hs hmv hr hrw hrc hdr ht hhs A.ncard n F A q v0 d g rfl
      hit hsup hout hd hg)

namespace FCT

def UNIT_FCT : Prop := HRT.WBA_ALL → HRT.SGN_ALL → HRT.FCT_A ∧ HRT.FCT_B

end FCT

namespace HXFCTAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem fullSupport (Q : CoxFactor) (q : Q.B →₀ ℝ) :
    NSupp Q Set.univ q := fun _ _ _ hi => (hi trivial).elim

private theorem sigma_zero (hD : WBA_D) {Q : CoxFactor} {g : Q.B →₀ ℝ}
    {z : Q.B → ℝ} (hg : IsPosRoot Q g) (hz : z ∈ SigmaT Q g) : rootForm Q g z = 0 := by
  obtain ⟨v, rfl⟩ := (U06dAux.toPi Q).surjective z
  exact (HXREAAux.eval_coe Q g v).trans ((hD Q).1 g v hg hz)

private theorem boundary_wall (hA : SGN_A) {Q : CoxFactor} {q v0 : Q.B →₀ ℝ}
    (hout : Out Q q v0) {z : Q.B → ℝ} (hc : z ∈ closure (Yf Q q v0))
    (hn : z ∉ Yf Q q v0) : ∃ g ∈ Nq Q q, z ∈ SigmaT Q g := by
  obtain ⟨v, rfl⟩ := (U06dAux.toPi Q).surjective z
  by_contra ho
  exact hn ((hA Q q v0 hout).2.2.2.2 v hc ho)

private theorem positiveRoots_finite (Q : CoxFactor) :
    {d | IsPosRoot Q d}.Finite :=
  (F70.Ncp.roots_finite Q.cs).subset fun _ hd => hd.1

private theorem avoidForms {Q : CoxFactor} {ι : Type*} [Finite ι]
    (L : ι → (Q.B → ℝ) →ₗ[ℝ] ℝ) (hn : ∀ i, ∃ v, L i v ≠ 0)
    {U : Set (Q.B → ℝ)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ v ∈ U, ∀ i, L i v ≠ 0 := by
  let G (i : ι) := {v | L i v ≠ 0}
  have op (i) : IsOpen (G i) :=
    isOpen_ne_fun (L i).continuous_of_finiteDimensional continuous_const
  have de (i) : Dense (G i) := by
    change Dense ((LinearMap.ker (L i) : Set (Q.B → ℝ))ᶜ)
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hi
    have ht := (LinearMap.ker (L i)).eq_top_of_nonempty_interior' hi
    obtain ⟨v, hv⟩ := hn i
    exact hv (show v ∈ LinearMap.ker (L i) by rw [ht]; trivial)
  obtain ⟨v, hv, hU⟩ := (dense_iInter_of_isOpen op de).exists_mem_open ho hu
  exact ⟨v, hU, Set.mem_iInter.mp hv⟩

private theorem genericSegment (Q : CoxFactor) (F : F16.Refl) {U V : Set (Q.B → ℝ)}
    (hU : IsOpen U) (hu : U.Nonempty) (hV : IsOpen V) (hv : V.Nonempty) :
    ∃ y ∈ U, ∃ z ∈ V, ∀ p ∈ segment ℝ y z, ∀ d g, IsPosRoot Q d → IsPosRoot Q g →
      rootForm Q d p = 0 → rootForm Q g p = 0 → g = d := by
  classical
  let P := {d : Q.B →₀ ℝ // IsPosRoot Q d}
  let _ : Finite P := (positiveRoots_finite Q).to_subtype
  let R (i : P) := rootForm Q i.val
  have nonzero (i : P) : ∃ v, R i v ≠ 0 := by
    refine ⟨⇑i.val, ?_⟩
    change rootForm Q i.val ⇑i.val ≠ 0
    rw [HXREAAux.eval_coe]
    have h : bf Q i.val i.val = 1 := F8.Roots.form_self_of_mem_roots Q.cs i.property.1
    simp [h]
  obtain ⟨y, hy, hyreg⟩ := avoidForms R nonzero hU hu
  let I := {ij : P × P // ij.1 ≠ ij.2}
  let D (k : I) := (R k.val.2 y) • R k.val.1 - (R k.val.1 y) • R k.val.2
  have separates (k : I) : ∃ v, D k v ≠ 0 := by
    rcases k with ⟨⟨i, j⟩, hne⟩
    have hji : j.val ≠ i.val := fun h => hne (Subtype.ext h.symm)
    obtain ⟨v, _, hi, hj⟩ := HXWALAux.separating_label Q F RSALL.slices i.property j.property hji
    refine ⟨⇑(lam Q v), ?_⟩
    change R j y * rootForm Q i.val ⇑(lam Q v) - R i y * rootForm Q j.val ⇑(lam Q v) ≠ 0
    simpa [HXREAAux.eval_coe, hi] using (mul_ne_zero (hyreg i) hj)
  obtain ⟨z, hz, hzreg⟩ := avoidForms D separates hV hv
  refine ⟨y, hy, z, hz, ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩ d g hd hg hd0 hg0
  let i : P := ⟨d, hd⟩
  let j : P := ⟨g, hg⟩
  change R i _ = 0 at hd0
  change R j _ = 0 at hg0
  simp only [map_add, map_smul, smul_eq_mul] at hd0 hg0
  have bn : b ≠ 0 := by
    rintro rfl
    simp_all
  by_contra ne
  let k : I := ⟨(i,j), fun h => ne (congrArg Subtype.val h).symm⟩
  apply hzreg k
  change R j y * R i z - R i y * R j z = 0
  apply (mul_eq_zero.mp (show b * (R j y * R i z - R i y * R j z) = 0 by
    linear_combination (R j y) * hd0 - (R i y) * hg0)).resolve_left bn

private theorem singletonFacet (hB : SGN_B) {Q : CoxFactor} (F : F16.Refl)
    {q v0 d v : Q.B →₀ ℝ} (hout : Out Q q v0) (hd : d ∈ Nq Q q)
    (hc : InCl Q q v0 v) (hr : Ro Q Set.univ v = {d}) :
    d ∈ FP Q F q v0 ∨ d ∈ FM Q F q v0 := by
  obtain ⟨s, hs, hsign, _⟩ := hB Q _ q v0 (fullSupport Q q) hout d hd v hc hr
  have he : epsJ F = s ∨ epsJ F = -s := by
    rcases hs with rfl | rfl <;> cases F <;> norm_num [epsJ]
  rcases he with he | he
  · exact Or.inl ⟨hd, ⟨v, hc, hr⟩, fun y hy => he.symm ▸ hsign y hy⟩
  · refine Or.inr ⟨hd, ⟨v, hc, hr⟩, fun y hy => ?_⟩
    rw [he, neg_mul]
    exact neg_lt_zero.mpr (hsign y hy)

theorem facetRegion (hD : WBA_D) (hA : SGN_A) (hB : SGN_B) : FCT_A := by
  classical
  intro Q F q v0 hout
  let S (d : Q.B →₀ ℝ) : (Q.B → ℝ) →ₗ[ℝ] ℝ := epsJ F • rootForm Q d
  let R := (⋂ d ∈ FP Q F q v0, {p | 0 < S d p}) ∩
    (⋂ d ∈ FM Q F q v0, {p | S d p < 0})
  have memR (p : Q.B → ℝ) : p ∈ R ↔
      (∀ d ∈ FP Q F q v0, 0 < S d p) ∧ ∀ d ∈ FM Q F q v0, S d p < 0 := by
    simp [R]
  have scalar (d v : Q.B →₀ ℝ) : S d ⇑v = epsJ F * bf Q d v := by
    change epsJ F * rootForm Q d ⇑v = _
    rw [HXREAAux.eval_coe]
  have hP : (FP Q F q v0).Finite := (positiveRoots_finite Q).subset fun _ hd => hd.1.1
  have hM : (FM Q F q v0).Finite := (positiveRoots_finite Q).subset fun _ hd => hd.1.1
  have ro : IsOpen R := (hP.isOpen_biInter fun d _ =>
    isOpen_lt continuous_const (S d).continuous_of_finiteDimensional).inter
    (hM.isOpen_biInter fun d _ => isOpen_lt (S d).continuous_of_finiteDimensional continuous_const)
  have rc : Convex ℝ R := (convex_iInter₂ fun d _ =>
    convex_halfSpace_gt (S d).isLinear 0).inter
    (convex_iInter₂ fun d _ => convex_halfSpace_lt (S d).isLinear 0)
  have yr : Yf Q q v0 ⊆ R := by
    intro p hp
    obtain ⟨v, rfl⟩ := (U06dAux.toPi Q).surjective p
    apply (memR _).2
    change (∀ d ∈ FP Q F q v0, 0 < S d ⇑v) ∧ ∀ d ∈ FM Q F q v0, S d ⇑v < 0
    simp only [scalar]
    exact ⟨fun d hd => hd.2.2 v hp, fun d hd => hd.2.2 v hp⟩
  obtain ⟨yo, yc, hbase, _⟩ := hA Q q v0 hout
  have yne : (Yf Q q v0).Nonempty := ⟨⇑v0, hbase⟩
  have rcl : R ⊆ closure (Yf Q q v0) := by
    intro u hu
    by_contra hn
    obtain ⟨y, hy, z, hz, unique⟩ := genericSegment Q F yo yne
      (ro.inter isClosed_closure.isOpen_compl) ⟨u, hu, hn⟩
    have pre := (convex_segment (𝕜 := ℝ) y z).isPreconnected
    obtain ⟨p, hp, hc, hpout⟩ := isPreconnected_closed_iff.mp pre
      (closure (Yf Q q v0)) (Yf Q q v0)ᶜ isClosed_closure yo.isClosed_compl
      (fun t _ => by by_cases h : t ∈ Yf Q q v0
                     · exact Or.inl (subset_closure h)
                     · exact Or.inr h)
      ⟨y, left_mem_segment .., subset_closure hy⟩
      ⟨z, right_mem_segment .., fun h => hz.2 (subset_closure h)⟩
    obtain ⟨d, hd, hwall⟩ := boundary_wall hA hout hc hpout
    have hd0 : rootForm Q d p = 0 := sigma_zero hD hd.1 hwall
    have pr := (memR p).1 (rc.segment_subset (yr hy) hz.1 hp)
    obtain ⟨v, rfl⟩ := (U06dAux.toPi Q).surjective p
    have hr : Ro Q Set.univ v = {d} := by
      ext g
      constructor
      · intro hg
        exact Set.mem_singleton_iff.mpr (unique _ hp d g hd.1 hg.1 hd0
          (sigma_zero hD hg.1 hg.2.2))
      · rintro (rfl : g = d)
        exact ⟨hd.1, fun _ hi => (hi trivial).elim, hwall⟩
    have hz0 : S d (U06dAux.toPi Q v) = 0 := by change epsJ F * _ = 0; rw [hd0, mul_zero]
    rcases singletonFacet hB F hout hd hc hr with hf | hf
    · exact (pr.1 d hf).ne' hz0
    · exact (pr.2 d hf).ne hz0
  have ry := interior_mono rcl
  rw [ro.interior_eq, yc.interior_closure_eq_interior_of_nonempty_interior
    (yo.interior_eq.symm ▸ yne), yo.interior_eq] at ry
  intro v
  change ⇑v ∈ Yf Q q v0 ↔ _
  simpa only [scalar] using ((show ⇑v ∈ Yf Q q v0 ↔ ⇑v ∈ R from ⟨fun h => yr h, fun h => ry h⟩).trans
    (memR ⇑v))

theorem facetWall (hC : WBA_C) (hD : WBA_D) (hE : WBA_E)
    (hA : SGN_A) (hB : SGN_B) : FCT_B := by
  intro Q F q v0 hout d hd w hw hw0
  have data : d ∈ Nq Q q ∧ ∃ u, InCl Q q v0 u ∧ Ro Q Set.univ u = {d} := by
    rcases hd with hp | hm
    · exact ⟨hp.1, hp.2.1⟩
    · exact ⟨hm.1, hm.2.1⟩
  obtain ⟨hdN, u, hu, hRo⟩ := data
  have hdu : d ∈ Ro Q Set.univ u := hRo.symm ▸ Set.mem_singleton d
  obtain ⟨s, _, hs, _, near⟩ := hB Q _ q v0 (fullSupport Q q) hout d hdN u hu hRo
  obtain ⟨v, hvnear, hvwall, hvgen⟩ := hC Q d u hdN.1 hdu.2.2
    {p | rootForm Q d p = 0 → p ∈ closure (Yf Q q v0) ∧ p ∈ SigmaT Q d} near
  have hv0 : rootForm Q d ⇑v = 0 := sigma_zero hD hdN.1 hvwall
  have hvc := (hvnear hv0).1
  have hwz := (HXREAAux.eval_coe Q d w).trans hw0
  have hseg : ⇑w ∈ closure (openSegment ℝ (⇑w : Q.B → ℝ) ⇑v) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨p, hloc, a, b, ha, hb, hab, he⟩ := mem_closure_iff_nhds.mp hseg
    {p | ∀ g, IsPosRoot Q g → p ∈ SigmaT Q g → ⇑w ∈ SigmaT Q g} (hE Q w)
  subst p
  have mix (g : Q.B →₀ ℝ) :
      rootForm Q g (a • ⇑w + b • ⇑v) = a * rootForm Q g ⇑w + b * rootForm Q g ⇑v := by
    simp
  have hz : rootForm Q d (a • ⇑w + b • ⇑v) = 0 := by rw [mix, hwz, hv0]; ring
  have hc := (hA Q q v0 hout).2.1.closure hw hvc ha.le hb.le hab
  have hn : a • ⇑w + b • ⇑v ∉ Yf Q q v0 := by
    intro h
    obtain ⟨y, hy⟩ := (U06dAux.toPi Q).surjective (a • ⇑w + b • ⇑v)
    change ⇑y = _ at hy
    rw [← hy, HXREAAux.eval_coe] at hz
    rw [← hy] at h
    simpa [hz] using hs y h
  obtain ⟨g, hg, hgp⟩ := boundary_wall hA hout hc hn
  have hgw := hloc g hg.1 hgp
  have hgz := sigma_zero hD hg.1 hgp
  rw [mix, sigma_zero hD hg.1 hgw, mul_zero, zero_add] at hgz
  have heq := hvgen g hg.1 ((HXREAAux.eval_coe Q g v).symm.trans
    ((mul_eq_zero.mp hgz).resolve_left hb.ne'))
  exact heq ▸ hgw

end HXFCTAux

theorem FCT.unitProof_FCT : FCT.UNIT_FCT := by
  rintro ⟨_, _, hC, hD, hE, _⟩ ⟨hA, hB, _⟩
  exact ⟨HXFCTAux.facetRegion hD hA hB, HXFCTAux.facetWall hC hD hE hA hB⟩

namespace GOR

def UNIT_GOR : Prop := HRT.GOR_A

end GOR

namespace HXGORAux

open F1 F16 F18 HXRF RSIDE HRT

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Separate a finite convex hull from a subspace in the quotient by that subspace. -/
theorem separateHull {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : Finset V) (P : Submodule ℝ V)
    (h : ∀ x ∈ convexHull ℝ (S : Set V), x ∉ P) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ s ∈ S, 0 < f s) ∧ ∀ x ∈ P, f x = 0 := by
  classical
  let e := (Module.finBasis ℝ (V ⧸ P)).equivFun
  let π := e.toLinearMap.comp P.mkQ
  have hker (x : V) : π x = 0 ↔ x ∈ P := by
    change e (P.mkQ x) = 0 ↔ x ∈ P
    rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hout : 0 ∉ convexHull ℝ (π '' (S : Set V)) := by
    rw [← π.image_convexHull]
    rintro ⟨x, hx, hzero⟩
    exact h x hx ((hker x).mp hzero)
  have hcompact := (S.finite_toSet.image π).isCompact_convexHull ℝ
  obtain ⟨l, a, hzero, hlt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcompact.isClosed hout
  rw [map_zero] at hzero
  refine ⟨l.toLinearMap.comp π, ?_, ?_⟩
  · intro s hs
    exact hzero.trans (hlt _ (subset_convexHull ℝ _ ⟨s, hs, rfl⟩))
  · intro x hx
    change l (π x) = 0
    rw [(hker x).mpr hx, map_zero]

/-- Represent a linear functional by the Coxeter form in its second argument. -/
theorem representFunctional (Q : CoxFactor) (f : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) :
    ∃ z, ∀ x, bf Q x z = f x := by
  let B : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) := F16.CoxeterMatrix.geometricForm Q.M
  have definite (x : Q.B →₀ ℝ) (hx : B x x = 0) : x = 0 := by
    by_contra hn
    exact (F16.Glue.geometricForm_pos Q.cs x hn).ne' hx
  have hB : B.Nondegenerate :=
    ⟨fun x hx => definite x (hx x), fun x hx => definite x (hx x)⟩
  refine ⟨(B.toDual hB).symm f, fun x => ?_⟩
  rw [U09b2Aux.pair_comm Q x]
  exact LinearMap.BilinForm.apply_toDual_symm_apply f x

end HXGORAux

theorem GOR.unitProof_GOR : GOR.UNIT_GOR := by
  classical
  intro Q S G hn
  let P := Submodule.span ℝ (G : Set (Q.B →₀ ℝ))
  have hmeet : ∃ x ∈ convexHull ℝ (S : Set (Q.B →₀ ℝ)), x ∈ P := by
    by_contra hempty
    let : Fintype Q.B := Q.instFintype
    obtain ⟨f, hf, hP⟩ := HXGORAux.separateHull S P (fun x hx hp => hempty ⟨x, hx, hp⟩)
    obtain ⟨z, hz⟩ := HXGORAux.representFunctional Q f
    exact hn ⟨z, fun s hs => (hz s) ▸ hf s hs,
      fun g hg => (hz g).trans (hP g (Submodule.subset_span hg))⟩
  obtain ⟨x, hx, hxP⟩ := hmeet
  obtain ⟨c, hc, hone, hsum⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨c, hc, ?_, hsum ▸ hxP⟩
  by_contra! hle
  have := Finset.sum_nonpos hle
  linarith

namespace VRA

def UNIT_VRA : Prop := DEFM.DEFM_A → HRT.WBA_ALL → HRT.SGN_ALL → HRT.FCT_A → HRT.GOR_A → HRT.HEQ_A → HRT.VRA_A ∧ HRT.VRA_B ∧ HRT.VRA_C

end VRA

namespace HXVRAAux

open F1 F16 F18 HXRF RSIDE HRT

open HXU06 Filter Set

open scoped Topology

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => Q.B →₀ ℝ

theorem represent (f : Module.Dual ℝ V) : ∃ r : V, ∀ g, bf Q g r = f g := by
  let B := gf Q
  have hd (x : V) (h : B x x = 0) : x = 0 := by
    by_contra hn
    exact (F16.Glue.geometricForm_pos Q.cs x hn).ne' h
  have hn : B.Nondegenerate := ⟨fun x h => hd x (h x), fun x h => hd x (h x)⟩
  refine ⟨(B.toDual hn).symm f, fun g => ?_⟩
  rw [U09b2Aux.pair_comm]
  exact LinearMap.BilinForm.apply_toDual_symm_apply f g

theorem perturbed (q : V) : ∃ q2, Per Q q q2 := by
  classical
  obtain ⟨r, hr⟩ := represent Q (HXWALAux.heightForm Q)
  let S := {g : V | IsPosRoot Q g ∧ 0 < bf Q g q}
  have hfin : S.Finite := (F70.Ncp.roots_finite Q.cs).subset (fun _ h => h.1.1)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ g ∈ S, 0 < bf Q g q - t * bf Q g r := by
    apply hfin.eventually_all.mpr
    intro g hg
    apply (isOpen_lt continuous_const (continuous_const.sub (continuous_id.mul continuous_const))).mem_nhds
    simpa using hg.2
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hgood⟩ := Filter.Eventually.exists (Filter.Eventually.and hpos
    (hev.filter_mono nhdsWithin_le_nhds))
  refine ⟨q - t • r, fun g => ?_⟩
  have eq : bf Q g (q - t • r) = bf Q g q - t * bf Q g r := by simp [bf]
  change (IsPosRoot Q g ∧ bf Q g (q - t • r) < 0) ↔
    (IsPosRoot Q g ∧ bf Q g q < 0) ∨ ((g ∈ roots Q.cs ∧ bf Q g q = 0) ∧ IsPosRoot Q g)
  rw [eq]
  constructor
  · rintro ⟨hg, hn⟩
    rcases lt_trichotomy (bf Q g q) 0 with h | h | h
    · exact Or.inl ⟨hg,h⟩
    · exact Or.inr ⟨⟨hg.1,h⟩,hg⟩
    · exact (hn.not_gt (hgood g ⟨hg,h⟩)).elim
  · rintro (⟨hg,hn⟩ | ⟨⟨_,hz⟩,hg⟩)
    · exact ⟨hg, sub_neg.mpr (hn.trans (mul_pos ht (by rw [hr]; exact HXWALAux.height_pos Q hg)))⟩
    · rw [hz, zero_sub, neg_lt_zero]
      exact ⟨hg, mul_pos ht ((hr g) ▸ HXWALAux.height_pos Q hg)⟩

theorem supp_all (q : V) : NSupp Q univ q := fun _ _ _ h => (h trivial).elim

theorem frontier_mono {q q2 r0 : V} (hp : Per Q q q2) :
    Yf Q q2 r0 ⊆ Yf Q q r0 := by
  apply connectedComponentIn_mono
  intro y hy
  rintro ⟨g,hg,hw⟩
  exact hy ⟨g,(hp g).2 (.inl hg),hw⟩

theorem out_mono {q q2 r0 : V} (hp : Per Q q q2) (ho : Out Q q2 r0) : Out Q q r0 := by
  rintro ⟨g,hg,hw⟩
  exact ho ⟨g,(hp g).2 (.inl hg),hw⟩

theorem facet_sign {q r0 d : V} (sb : SGN_B) (ho : Out Q q r0) (hd : d ∈ Nq Q q)
    (hw : ∃ v, InCl Q q r0 v ∧ Ro Q univ v = {d}) (a : ℝ)
    (h0 : 0 < a * bf Q d r0) (hr : r0 ∈ SNV.Yc Q q r0) :
    ∀ y ∈ SNV.Yc Q q r0, 0 < a * bf Q d y := by
  obtain ⟨v,hv,hs⟩ := hw
  obtain ⟨s, hsign, hall, _⟩ := sb Q univ q r0 (supp_all Q q) ho d hd v hv hs
  intro y hy
  rcases mul_pos_iff.mp h0 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases hsign with rfl | rfl <;>
    have hr' := hall r0 hr <;> have hy' := hall y hy <;>
    simp only [one_mul, neg_one_mul, neg_pos] at hr' hy' <;>
    first | exact mul_pos ha hy' | exact mul_pos_of_neg_of_neg ha hy' | linarith

theorem pieces (sg : SGN_ALL) : VRA_A := by
  intro Q F q
  refine ⟨perturbed Q q, ?_⟩
  intro q2 hp r0 ho
  have inc := frontier_mono Q (r0 := r0) hp
  have hq := out_mono Q hp ho
  have incl : ∀ {v}, InCl Q q2 r0 v → InCl Q q r0 v := fun h => closure_mono inc h
  have rR := (sg.1 Q q2 r0 ho).2.2.1
  have rY := (sg.1 Q q r0 hq).2.2.1
  refine ⟨hq, (fun _ h => inc h), ?_, ?_, ?_⟩
  · intro d hd hn
    obtain ⟨v,hv,hu⟩ := hd.2.1
    have hw : ∃ u, InCl Q q r0 u ∧ Ro Q univ u = {d} := ⟨v, incl hv, hu⟩
    exact ⟨hn, hw, facet_sign Q sg.2.1 hq hn hw _ (hd.2.2 r0 rR) rY⟩
  · intro d hd hn
    obtain ⟨v,hv,hu⟩ := hd.2.1
    have hw : ∃ u, InCl Q q r0 u ∧ Ro Q univ u = {d} := ⟨v, incl hv, hu⟩
    have hr := hd.2.2 r0 rR
    have hh := facet_sign Q sg.2.1 hq hn hw (-epsJ F) (by linarith) rY
    exact ⟨hn, hw, fun y hy => by have := hh y hy; linarith⟩
  · intro g hg hz
    have hw : ∃ v, InCl Q q2 r0 v ∧ Ro Q univ v = {g} := hg.elim (fun h => h.2.1) (fun h => h.2.1)
    obtain ⟨v,hv,hu⟩ := hw
    have hmem : g ∈ Ro Q univ v := hu ▸ mem_singleton g
    have hn : g ∉ Nq Q q := fun h => (show bf Q g q < 0 from h.2).ne hz.2
    refine ⟨hmem.1, hmem.2.1, hn, v, (sg.1 Q q r0 hq).2.2.2.2 v (incl hv) ?_, hmem.2.2⟩
    rintro ⟨d,hd,hdw⟩
    have hm : d ∈ Ro Q univ v := ⟨hd.1, supp_all Q q d hd, hdw⟩
    rw [hu, mem_singleton_iff] at hm
    exact hn (hm ▸ hd)

/-- Match one evaluation on positive facets and another on negative facets. -/
theorem match_facets (df : DEFM.DEFM_A) (he : HEQ_A) (F : Refl)
    {q r0 : V} (ho : Out Q q r0) (x y : V) :
    ∃ z : V, (∀ d ∈ FP Q F q r0, bf Q d z = bf Q d x) ∧
      ∀ e ∈ FM Q F q r0, bf Q e z = bf Q e y := by
  classical
  obtain ⟨add₁, add₂, sc, sym⟩ := df Q F
  let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ (DIMC.EF Q F)
    add₁ (fun c a b => (sc c a b).1) add₂ (fun c a b => (sc c a b).2)
  let W := Submodule.span ℝ (FP Q F q r0)
  let A := B.restrict W
  have hd (u : W) (hu : A u u = 0) : u = 0 := by
    apply Subtype.ext
    by_contra hn
    have h := sym u u
    change DIMC.EF Q F u u = 0 at hu
    have hpos := F16.Glue.geometricForm_pos Q.cs u.val hn
    change 0 < bf Q u.val u.val at hpos
    linarith
  have hA : A.Nondegenerate := ⟨fun u h => hd u (h u), fun u h => hd u (h u)⟩
  let L := ((gf Q).flip (x - y)).comp W.subtype
  let p : W := (A.toDual hA).symm L
  have hmatch (d : W) : B p.val d.val = bf Q d.val (x - y) :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B := A) (hB := hA) L d
  obtain ⟨v, hv⟩ := represent Q (B p.val)
  refine ⟨v + y, ?_, ?_⟩
  · intro d hd
    have h := hmatch ⟨d, Submodule.subset_span hd⟩
    change B p.val d = bf Q d (x - y) at h
    rw [show bf Q d (v + y) = bf Q d v + bf Q d y from map_add _ _ _, hv, h]
    simp [bf]
  · intro e hm
    have hW : W ≤ LinearMap.ker (B.flip e) := by
      apply Submodule.span_le.mpr
      intro d hd
      exact he Q F univ q r0 (supp_all Q q) ho d hd e hm
    have hz : B p.val e = 0 := hW p.property
    rw [show bf Q e (v + y) = bf Q e v + bf Q e y from map_add _ _ _, hv, hz, zero_add]

/-- Non-strict facet inequalities describe the closure: approach along the interior ray. -/
theorem closure_of_weak (fc : FCT_A) (F : Refl) {q r0 z : V}
    (ho : Out Q q r0) (hr : r0 ∈ SNV.Yc Q q r0)
    (hp : ∀ d ∈ FP Q F q r0, 0 ≤ epsJ F * bf Q d z)
    (hm : ∀ e ∈ FM Q F q r0, epsJ F * bf Q e z ≤ 0) : InCl Q q r0 z := by
  have hcont : Continuous (fun t : ℝ => (⇑z : Q.B → ℝ) + t • (⇑r0 : Q.B → ℝ)) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => (⇑z : Q.B → ℝ) + t • (⇑r0 : Q.B → ℝ))
      (𝓝[>] 0) (𝓝 ⇑z) := by
    simpa only [ContinuousWithinAt, zero_smul, add_zero] using
      (hcont.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (0 : ℝ) < t at ht
  change z + t • r0 ∈ SNV.Yc Q q r0
  apply (fc Q F q r0 ho _).2
  have hR := (fc Q F q r0 ho _).1 hr
  have eq (g : V) : epsJ F * bf Q g (z + t • r0) =
      epsJ F * bf Q g z + t * (epsJ F * bf Q g r0) := by simp [bf]; ring
  constructor
  · intro d hd
    rw [eq]
    exact add_pos_of_nonneg_of_pos (hp d hd) (mul_pos ht (hR.1 d hd))
  · intro e he
    rw [eq]
    exact add_neg_of_nonpos_of_neg (hm e he) (mul_neg_of_pos_of_neg ht (hR.2 e he))

theorem weak_on_closure {q r0 z : V} (hz : InCl Q q r0 z) (a : ℝ) (d : V)
    (h : ∀ y ∈ SNV.Yc Q q r0, 0 ≤ a * bf Q d y) : 0 ≤ a * bf Q d z := by
  let K := {v : Q.B → ℝ | 0 ≤ a * rootForm Q d v}
  have hK : IsClosed K := isClosed_le continuous_const (continuous_const.mul
    (rootForm Q d).continuous_of_finiteDimensional)
  have hsub : Yf Q q r0 ⊆ K := by
    intro v hv
    obtain ⟨u, rfl⟩ := (U06dAux.toPi Q).surjective v
    change 0 ≤ a * rootForm Q d (⇑u)
    rw [HXREAAux.eval_coe]
    exact h u hv
  have h' : ⇑z ∈ K := (closure_minimal hsub hK) hz
  change 0 ≤ a * rootForm Q d (⇑z) at h'
  rwa [HXREAAux.eval_coe] at h'

/-- Interpolate the prescribed positive-facet evaluations while fixing all negative ones. -/
theorem piece_point (df : DEFM.DEFM_A) (sg : SGN_A) (fc : FCT_A) (he : HEQ_A)
    (F : Refl) {q q2 r0 : V} (hp : Per Q q q2) (ho : Out Q q2 r0) (t : ℝ) (ht : 0 ≤ t) :
    ∃ z, InCl Q q2 r0 z ∧ z ∈ SNV.Yc Q q r0 ∧
      (∀ g ∈ GM Q F q q2 r0, bf Q g z = 0) ∧
      ∀ g ∈ GP Q F q q2 r0, epsJ F * bf Q g z = t * (epsJ F * bf Q g r0) := by
  have eps : epsJ F = 1 ∨ epsJ F = -1 := by cases F <;> norm_num [epsJ]
  have hq := out_mono Q hp ho
  have hr := (sg Q q2 r0 ho).2.2.1
  have hR := (fc Q F q2 r0 ho r0).1 hr
  have nonpos (g : V) (hg : g ∈ Nq Q q2) : bf Q g q ≤ 0 := by
    rcases (hp g).1 hg with h | h
    · exact le_of_lt h.2
    · exact le_of_eq h.1.2
  let u := epsJ F • q
  obtain ⟨z, hpz, hmz⟩ := match_facets Q df he F ho (-u + t • r0) u
  have pp (d : V) (hd : d ∈ FP Q F q2 r0) :
      epsJ F * bf Q d z = -bf Q d q + t * (epsJ F * bf Q d r0) := by
    rw [hpz d hd]
    rcases eps with h | h <;> simp [u,h,bf]
    all_goals ring
  have mm (e : V) (hm : e ∈ FM Q F q2 r0) : epsJ F * bf Q e z = bf Q e q := by
    rw [hmz e hm]
    rcases eps with h | h <;> simp [u,h,bf]
  have shift (g : V) (k : ℝ) : epsJ F * bf Q g (z + k • u) =
      epsJ F * bf Q g z + k * bf Q g q := by
    rcases eps with h | h <;> simp [u,h,bf]
    all_goals ring
  have hc (k : ℝ) (hk₁ : -1 ≤ k) (hk₂ : k ≤ 1) : InCl Q q2 r0 (z + k • u) := by
    apply closure_of_weak Q fc F ho hr
    · intro d hd
      rw [shift, pp d hd]
      have h := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hk₂) (nonpos d hd.1)
      linarith [mul_nonneg ht (hR.1 d hd).le]
    · intro e hm
      rw [shift, mm e hm]
      have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + k by linarith) (nonpos e hm.1)
      linarith
  have hcY (k : ℝ) (hk₁ : -1 ≤ k) (hk₂ : k ≤ 1) : InCl Q q r0 (z + k • u) :=
    closure_mono (frontier_mono Q hp) (hc k hk₁ hk₂)
  refine ⟨z, by simpa only [zero_smul, add_zero] using hc 0 (by norm_num) (by norm_num),
    (fc Q F q r0 hq z).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d hd
    have hw := weak_on_closure Q (hcY 1 (by norm_num) (by norm_num)) (epsJ F) d
      (fun y hy => (hd.2.2 y hy).le)
    rw [shift, one_mul] at hw
    have hn : bf Q d q < 0 := hd.1.2
    linarith
  · intro e hm
    have hw := weak_on_closure Q (hcY (-1) (by norm_num) (by norm_num)) (-epsJ F) e
      (fun y hy => by have h := hm.2.2 y hy; linarith)
    rw [neg_mul, shift, neg_one_mul] at hw
    have hn : bf Q e q < 0 := hm.1.2
    linarith
  · intro g hg
    have h := mm g hg.1
    rw [show bf Q g q = 0 from hg.2.2] at h
    rcases eps with heps | heps <;> simpa [heps] using h
  · intro g hg
    simpa only [show bf Q g q = 0 from hg.2.2, neg_zero, zero_add] using pp g hg.1

theorem pieces_positive (df : DEFM.DEFM_A) (sg : SGN_A) (fc : FCT_A) (he : HEQ_A) : VRA_B := by
  intro Q F q q2 r0 hp ho
  obtain ⟨z,hc,hy,hm,hp'⟩ := piece_point Q df sg fc he F hp ho 1 (by norm_num)
  refine ⟨z,hc,hy,hm, fun g hg => ?_⟩
  rw [hp' g hg, one_mul]
  exact hg.1.2.2 r0 (sg Q q2 r0 ho).2.2.1

theorem pieces_zero (df : DEFM.DEFM_A) (sg : SGN_A) (fc : FCT_A) (he : HEQ_A) : VRA_C := by
  rintro Q F q q2 r0 hp ho ⟨g,hg⟩
  obtain ⟨z,hc,hy,hm,hp'⟩ := piece_point Q df sg fc he F hp ho 0 le_rfl
  refine ⟨z,hc,hy,hm,g,hg,?_⟩
  have h := hp' g hg
  cases F <;> simpa [epsJ] using h

end HXVRAAux

theorem VRA.unitProof_VRA : VRA.UNIT_VRA := by
  intro df _ sg fc _ he
  exact ⟨HXVRAAux.pieces sg, HXVRAAux.pieces_positive df sg.1 fc he,
    HXVRAAux.pieces_zero df sg.1 fc he⟩

namespace VCL

def UNIT_VCL : Prop := HRT.WBA_ALL → HRT.SGN_ALL → HRT.FCT_A → HRT.FCT_B → HRT.VRA_A → HRT.VRA_B → HRT.VRA_C → HRT.VCL_A ∧ HRT.VCL_B

end VCL

namespace HXVCLAux

open F1 F16 F18 HXRF RSIDE HRT

open Filter Set

open scoped Topology

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => Q.B →₀ ℝ

theorem span_perp {S : Set V} {z : V} (h : ∀ g ∈ S, bf Q g z = 0)
    {g : V} (hg : g ∈ Submodule.span ℝ S) : bf Q g z = 0 := by
  exact (Submodule.span_le.mpr
    (show S ⊆ LinearMap.ker ((F16.CoxeterMatrix.geometricForm Q.M).flip z) from h)) hg

theorem climb (s : SGN_A) (f : FCT_B) (b : VRA_B) (c : VRA_C) (a : VCL_A) : VCL_B := by
  classical
  intro Q F q q2 y0 per out r hr rout
  let W (x : Q.B →₀ ℝ) := Submodule.span ℝ (GM Q F q q2 x)
  let n := Module.finrank ℝ (Q.B →₀ ℝ)
  induction hn : n - Module.finrank ℝ (W r) using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases he : GP Q F q q2 r = ∅
    · exact ⟨r,hr,rout,he,le_rfl⟩
    obtain ⟨w,wcl,wy,wm,g,hg,gw⟩ := c Q F q q2 r per rout (Set.nonempty_iff_ne_empty.mpr he)
    have eqY := ((s Q q y0 out).2.2.2.1 r hr).2
    change ⇑w ∈ Yf Q q r at wy
    rw [eqY] at wy
    obtain ⟨r₁,h₁,o₁,hspan⟩ := a Q F q q2 y0 per out w wy
    have incl : W r ≤ W r₁ := by
      apply Submodule.span_le.mpr
      intro x hx
      exact hspan x hx.2 hx.1.1.1
        (f Q F q2 r rout x (Or.inr hx.1) w wcl (wm x hx))
    have hg₁ : g ∈ W r₁ := hspan g hg.2 hg.1.1.1
      (f Q F q2 r rout g (Or.inl hg.1) w wcl gw)
    obtain ⟨z,_,_,zm,zp⟩ := b Q F q q2 r per rout
    have ltW : W r < W r₁ := lt_of_le_of_ne incl (by
      intro eq
      have hz := span_perp Q zm (eq.symm ▸ hg₁ : g ∈ W r)
      have hpos := zp g hg
      simp [hz] at hpos)
    have hd := Submodule.finrank_lt_finrank_of_lt ltW
    have hb : Module.finrank ℝ (W r₁) ≤ n := (W r₁).finrank_le
    obtain ⟨r',hr',ho',he',hi'⟩ := ih _ (by omega : n - Module.finrank ℝ (W r₁) < k)
      r₁ h₁ o₁ rfl
    exact ⟨r',hr',ho',he',incl.trans hi'⟩

theorem ray_tendsto (w v : V) :
    Tendsto (fun t : ℝ => (⇑(w + t • v) : Q.B → ℝ)) (𝓝[>] 0) (𝓝 ⇑w) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun t : ℝ => w i + t * v i) (𝓝 0) (𝓝 (w i))
  have hc : Tendsto (fun t : ℝ => w i + t * v i) (𝓝 0) (𝓝 (w i + 0 * v i)) :=
    (show Continuous (fun t : ℝ => w i + t * v i) by fun_prop).continuousAt
  simpa only [zero_mul,add_zero] using hc

theorem ray_pair (d w v : V) (t : ℝ) :
    bf Q d (w + t • v) = bf Q d w + t * bf Q d v := by simp [bf]

theorem ray_signs (F : Refl) (w v : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ roots Q.cs,
      (0 < epsJ F * bf Q d w → 0 < epsJ F * bf Q d (w + t • v)) ∧
      (epsJ F * bf Q d w < 0 → epsJ F * bf Q d (w + t • v) < 0) := by
  apply (Filter.eventually_all_finite (F70.Ncp.roots_finite Q.cs)).mpr
  intro d _
  let f := fun t : ℝ => epsJ F * (bf Q d w + t * bf Q d v)
  have hc : Continuous f := by dsimp [f]; fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply Filter.Eventually.and
  · by_cases h : 0 < epsJ F * bf Q d w
    · have e : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t :=
        (isOpen_lt continuous_const hc).mem_nhds (show 0 < f 0 by simpa [f])
      exact e.mono fun t ht _ => by simpa only [ray_pair, f] using ht
    · exact .of_forall fun _ hh => (h hh).elim
  · by_cases h : epsJ F * bf Q d w < 0
    · have e : ∀ᶠ t in 𝓝 (0 : ℝ), f t < 0 :=
        (isOpen_lt hc continuous_const).mem_nhds (show f 0 < 0 by simpa [f])
      exact e.mono fun t ht _ => by simpa only [ray_pair, f] using ht
    · exact .of_forall fun _ hh => (h hh).elim

theorem negative_piece (s : SGN_A) (f : FCT_A) (vr : VRA_A) (wd : WBA_D)
    (F : Refl) (q q2 y0 w : V) (per : Per Q q q2) (out : Out Q q y0)
    (hw : w ∈ SNV.Yc Q q y0) :
    ∃ r ∈ SNV.Yc Q q y0, Out Q q2 r ∧
      ∀ k : V, (∀ d ∈ GM Q F q q2 r, bf Q d k = bf Q d (epsJ F • q2)) →
        ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • k ∈ SNV.Yc Q q2 r := by
  classical
  let v := epsJ F • q2
  let L := fun (d x : V) => epsJ F * bf Q d x
  have step (d : V) (hd : d ∈ HXU06.Nq Q q2) : L d v < 0 := by
    have h : bf Q d q2 < 0 := hd.2
    cases F <;> simpa [L,v,epsJ,bf] using h
  have ray (d k : V) (t : ℝ) : L d (w + t • k) = L d w + t * L d k := by
    dsimp [L]; rw [ray_pair]; ring
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • v ∈ SNV.Yc Q q y0 :=
    (ray_tendsto Q w v).eventually ((s Q q y0 out).1.mem_nhds
    (show ⇑w ∈ Yf Q q y0 from hw))
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hY,hs⟩ := (positive.and (near.and (ray_signs Q F w v))).exists
  let r := w + t • v
  change r ∈ SNV.Yc Q q y0 at hY
  have zeroNeg (d : V) (hd : d ∈ HXU06.Nq Q q2) (hz : L d w = 0) : L d r < 0 := by
    change L d (w + t • v) < 0
    rw [ray,hz,zero_add]
    exact mul_neg_of_pos_of_neg ht (step d hd)
  have or2 : Out Q q2 r := by
    rintro ⟨d,hd,hr⟩
    have z := (wd Q).1 d r hd.1 hr
    have z' : L d r = 0 := by simp [L,z]
    rcases lt_trichotomy (L d w) 0 with hn | hz | hp
    · exact ((hs d hd.1.1).2 hn).ne z'
    · exact (zeroNeg d hd hz).ne z'
    · exact ((hs d hd.1.1).1 hp).ne' z'
  refine ⟨r,hY,or2,?_⟩
  have wold : w ∈ SNV.Yc Q q r := by
    change ⇑w ∈ Yf Q q r
    rw [((s Q q y0 out).2.2.2.1 r hY).2]
    exact hw
  have rr := (s Q q2 r or2).2.2.1
  intro k hk
  filter_upwards [ray_signs Q F w k, (self_mem_nhdsWithin :
    ∀ᶠ t' : ℝ in 𝓝[>] 0, 0 < t')] with t' signs ht'
  apply (f Q F q2 r or2 _).mpr
  constructor
  · intro d hd
    have pos := hd.2.2 r rr
    apply (signs d hd.1.1.1).1
    rcases lt_trichotomy (L d w) 0 with hn | hz | hp
    · exact ((not_lt_of_gt pos) ((hs d hd.1.1.1).2 hn)).elim
    · exact ((not_lt_of_gt pos) (zeroNeg d hd.1 hz)).elim
    · exact hp
  · intro d hd
    have neg := hd.2.2 r rr
    rcases lt_trichotomy (L d w) 0 with hn | hz | hp
    · exact (signs d hd.1.1.1).2 hn
    · have phi : d ∈ RSD.PhiG Q q := by
        rcases (per d).mp hd.1 with old | h
        · have facet := ((vr Q F q).2 q2 per r or2).2.2.2.1 d hd old
          exact ((facet.2.2 w wold).ne hz).elim
        · exact h.1
      have eq : L d k = L d v := by unfold L; rw [hk d ⟨hd,phi⟩]
      change L d (w + t' • k) < 0
      rw [ray,hz,zero_add,eq]
      exact mul_neg_of_pos_of_neg ht' (step d hd.1)
    · exact ((not_lt_of_gt ((hs d hd.1.1.1).1 hp)) neg).elim

theorem coeff_sum_gt_one {d p p' : V} (hd : IsPosRoot Q d) (hp : IsPosRoot Q p)
    (hp' : IsPosRoot Q p') (hne : p ≠ p') {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eq : d = a • p + b • p') : 1 < a + b := by
  let B := F16.CoxeterMatrix.geometricForm Q.M
  have norm (x : V) (hx : IsPosRoot Q x) : B x x = 1 :=
    F8.Roots.form_self_of_mem_roots Q.cs hx.1
  have symm : B p' p = B p p' := U09b2Aux.pair_comm Q p' p
  have pos : 0 < B (p-p') (p-p') := F16.Glue.geometricForm_pos Q.cs _ (sub_ne_zero.mpr hne)
  simp only [map_sub,LinearMap.sub_apply,norm p hp,norm p' hp',symm] at pos
  have lt : B p p' < 1 := by linarith
  have e := norm d hd
  rw [eq] at e
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    norm p hp,norm p' hp',symm] at e
  have sq : 1 < (a+b)^2 := by nlinarith only [e,mul_pos (mul_pos ha hb) (sub_pos.mpr lt)]
  by_contra! le
  nlinarith only [sq,mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 1 + (a+b) by linarith)]

theorem extremal_root (T : Set V) (pos : ∀ x ∈ T, IsPosRoot Q x)
    (q2 z : V) (neg : ∀ x ∈ T, bf Q x q2 < 0)
    (hit : ∃ x ∈ T, 0 < bf Q x z) :
    ∃ d ∈ T, 0 < bf Q d z ∧ ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' →
      ∀ a b : ℝ, 0 < a → 0 < b → d ≠ a • p + b • p' := by
  classical
  let h := fun x : V => -bf Q x q2
  let f := fun x : V => bf Q x z / h x
  have hpos (x : V) (hx : x ∈ T) : 0 < h x := neg_pos.mpr (neg x hx)
  have fin : T.Finite := (F70.Ncp.roots_finite Q.cs).subset fun x hx => (pos x hx).1
  obtain ⟨x,hx,xz⟩ := hit
  obtain ⟨m,hm,maxi⟩ := Set.exists_max_image T f fin ⟨x,hx⟩
  let M := {p ∈ T | f p = f m}
  have Mf : M.Finite := fin.subset fun _ hp => hp.1
  obtain ⟨d,hd,mini⟩ := Set.exists_min_image M h Mf ⟨m,hm,rfl⟩
  have fm : 0 < f m := lt_of_lt_of_le (div_pos xz (hpos x hx)) (maxi x hx)
  have maxval (p : V) (hp : p ∈ T) : bf Q p z ≤ f m * h p :=
    (div_le_iff₀ (hpos p hp)).mp (maxi p hp)
  have dz := (div_eq_iff (hpos d hd.1).ne').mp hd.2
  refine ⟨d,hd.1,dz.symm ▸ mul_pos fm (hpos d hd.1),?_⟩
  intro p hp p' hp' hne a b ha hb eq
  have hlin : h d = a * h p + b * h p' := by simp [h,eq,bf]; ring
  have zlin : bf Q d z = a * bf Q p z + b * bf Q p' z := by simp [eq,bf]
  have zero : a * (f m * h p - bf Q p z) + b * (f m * h p' - bf Q p' z) = 0 := by
    rw [hlin] at dz
    linarith only [dz,zlin]
  have zp : bf Q p z = f m * h p := by
    apply le_antisymm (maxval p hp)
    by_contra! hh
    linarith only [zero,mul_pos ha (sub_pos.mpr hh),
      mul_nonneg hb.le (sub_nonneg.mpr (maxval p' hp'))]
  have zp' : bf Q p' z = f m * h p' := by
    rw [zp,sub_self,mul_zero,zero_add] at zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hb.ne')).symm
  have lo := mini p ⟨hp,(div_eq_iff (hpos p hp).ne').mpr zp⟩
  have lo' := mini p' ⟨hp',(div_eq_iff (hpos p' hp').ne').mpr zp'⟩
  have ab := coeff_sum_gt_one Q (pos _ hd.1) (pos _ hp) (pos _ hp') hne ha hb eq
  nlinarith only [hlin,mul_nonneg ha.le (sub_nonneg.mpr lo),
    mul_nonneg hb.le (sub_nonneg.mpr lo'),mul_pos (sub_pos.mpr ab) (hpos d hd.1)]

theorem normal_witness (W : Submodule ℝ V) {g : V} (hg : g ∉ W) :
    ∃ z : V, (∀ x ∈ W, bf Q x z = 0) ∧ 0 < bf Q g z := by
  obtain ⟨p,hp,hproj⟩ := HXRSDAux.projectPairing Q W g
  let z := g - p
  have ortho (x : V) (hx : x ∈ W) : bf Q x z = 0 := by
    change (F16.CoxeterMatrix.geometricForm Q.M x) (g-p) = 0
    rw [map_sub]; exact sub_eq_zero.mpr (hproj x hx).symm
  have nz : z ≠ 0 := fun h => hg ((sub_eq_zero.mp h : g = p) ▸ hp)
  have pos : 0 < bf Q z z := F16.Glue.geometricForm_pos Q.cs z nz
  have eq : bf Q z z = bf Q g z - bf Q p z := by
    exact congrArg (fun l : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ => l z)
      ((F16.CoxeterMatrix.geometricForm Q.M).map_sub g p)
  rw [eq,ortho p hp,sub_zero] at pos
  exact ⟨z,ortho,pos⟩

theorem capture (wb : WBA_ALL) (s : SGN_A) (f : FCT_A) (vr : VRA_A) : VCL_A := by
  classical
  intro Q F q q2 y0 per out w hw
  obtain ⟨r,hr,ro,stay⟩ := negative_piece Q s f vr wb.2.2.2.1 F q q2 y0 w per out hw
  refine ⟨r,hr,ro,?_⟩
  intro g hg gp gw
  by_contra missed
  let W := Submodule.span ℝ (GM Q F q q2 r)
  obtain ⟨z,orth,zg⟩ := normal_witness Q W missed
  let T := {x : Q.B →₀ ℝ | x ∈ RSD.PhiG Q q ∧ IsPosRoot Q x ∧ ⇑w ∈ HXU06.SigmaT Q x}
  have pert (x : Q.B →₀ ℝ) (hx : x ∈ T) : x ∈ HXU06.Nq Q q2 :=
    (per x).mpr (Or.inr ⟨hx.1,hx.2.1⟩)
  obtain ⟨d,hd,dz,indecomp⟩ := extremal_root Q T (fun _ h => h.2.1) q2 z
    (fun x hx => (pert x hx).2) ⟨g,⟨hg,gp,gw⟩,zg⟩
  have outside := ((s Q q y0 out).2.2.2.1 w hw).1
  have nonneg (p : Q.B →₀ ℝ) (hp : IsPosRoot Q p) (pw : ⇑w ∈ HXU06.SigmaT Q p) :
      0 ≤ bf Q p q := le_of_not_gt fun hn => outside ⟨p,⟨hp,hn⟩,pw⟩
  have wall := wb.2.2.2.2.2 Q d w hd.2.1 hd.2.2 (by
    intro p p' hp hp' pw pw' hne a b ha hb eq
    have h := hd.1.2
    change bf Q d q = 0 at h
    have sum : a * bf Q p q + b * bf Q p' q = 0 := by simpa [eq,bf] using h
    have pq := nonneg p hp pw
    have pq' := nonneg p' hp' pw'
    have zeros := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le pq) (mul_nonneg hb.le pq')).mp sum
    exact indecomp p ⟨⟨hp.1,(mul_eq_zero.mp zeros.1).resolve_left ha.ne'⟩,hp,pw⟩ p'
      ⟨⟨hp'.1,(mul_eq_zero.mp zeros.2).resolve_left hb.ne'⟩,hp',pw'⟩ hne a b ha hb eq)
  let v := epsJ F • q2
  let c := bf Q d v / bf Q d z
  let k := v - c • z
  have dk : bf Q d k = 0 := by
    change (F16.CoxeterMatrix.geometricForm Q.M d) (v - c • z) = 0
    rw [map_sub _ v (c • z),map_smul (F16.CoxeterMatrix.geometricForm Q.M d) c z]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (bf Q d v) dz.ne').symm
  have inR := stay k (by
    intro x hx
    have hz := orth x (Submodule.subset_span hx)
    simp [k,v,bf] at hz ⊢
    rw [hz]; simp)
  have near := (ray_tendsto Q w k).eventually wall
  obtain ⟨t,rt,wt⟩ := (inR.and near).exists
  have dw := (wb.2.2.2.1 Q).1 d w hd.2.1 hd.2.2
  have zero : HXU06.rootForm Q d ⇑(w + t • k) = 0 := by
    rw [HXREAAux.eval_coe,ray_pair,dw,dk]; ring
  exact ((s Q q2 r ro).2.2.2.1 _ rt).1 ⟨d,pert d hd,wt zero⟩

end HXVCLAux

theorem VCL.unitProof_VCL : VCL.UNIT_VCL := by
  intro wb sg fa fb va vb vc
  have a := HXVCLAux.capture wb sg.1 fa va
  exact ⟨a,HXVCLAux.climb sg.1 fb vb vc a⟩

namespace VEN

def UNIT_VEN : Prop := DEFM.DEFM_A → HRT.SGN_ALL → HRT.FCT_A → HRT.GOR_A → HRT.HHS_A → HRT.HEQ_A → HRT.VRA_A → HRT.VRA_B → HRT.VCL_A → HRT.VCL_B → HRT.VEN_A ∧ HRT.VEN_B

end VEN

namespace HXVENAux

open F1 F16 F18 HXRF RSIDE HRT

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl)

local notation "V" => Q.B →₀ ℝ

private noncomputable def efLeft (hd : DEFM.DEFM_A) (y : V) : V →ₗ[ℝ] ℝ where
  toFun x := DIMC.EF Q F x y
  map_add' x x' := (hd Q F).1 x x' y
  map_smul' c x := ((hd Q F).2.2.1 c x y).1

private noncomputable def efRight (hd : DEFM.DEFM_A) (x : V) : V →ₗ[ℝ] ℝ where
  toFun y := DIMC.EF Q F x y
  map_add' y y' := (hd Q F).2.1 x y y'
  map_smul' c y := ((hd Q F).2.2.1 c x y).2

private theorem weight_zero (T : Finset V) (c : V → ℝ)
    (hp : ∀ t ∈ T, IsPosRoot Q t) (hc : ∀ t ∈ T, 0 ≤ c t)
    (hz : ∑ t ∈ T, c t • t = 0) : ∀ t ∈ T, c t = 0 := by
  intro t ht
  by_contra h
  have hpos := lt_of_le_of_ne (hc t ht) (Ne.symm h)
  have eqn := congrArg (HXWALAux.heightForm Q) hz
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at eqn
  exact (Finset.sum_pos'
    (fun u hu => mul_nonneg (hc u hu) (HXWALAux.height_pos Q (hp u hu)).le)
    ⟨t, ht, mul_pos hpos (HXWALAux.height_pos Q (hp t ht))⟩).ne' eqn

private theorem separate_roots (hd : DEFM.DEFM_A) (hg : GOR_A)
    (P M : Finset V) (hp : ∀ p ∈ P, IsPosRoot Q p) (hm : ∀ m ∈ M, IsPosRoot Q m)
    (hcross : ∀ p ∈ P, ∀ m ∈ M, DIMC.EF Q F p m ≤ 0) :
    ∃ z : V, (∀ p ∈ P, 0 < bf Q p z) ∧ ∀ m ∈ M, bf Q m z < 0 := by
  classical
  let N := M.image (fun x => -x)
  let S := P ∪ N
  have memP (p) (h : p ∈ P) : p ∈ S := Finset.mem_union_left _ h
  have memN (m) (h : m ∈ M) : -m ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have disj : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.mp hn
    have a := HXWALAux.height_pos Q (hp _ hx)
    have b := HXWALAux.height_pos Q (hm _ hm')
    rw [map_neg] at a
    linarith
  by_contra no
  have infeasible : ¬ ∃ z : V, (∀ s ∈ S, 0 < bf Q s z) ∧
      ∀ g ∈ (∅ : Finset V), bf Q g z = 0 := by
    rintro ⟨z, hz, _⟩
    apply no
    refine ⟨z, fun p h => hz p (memP p h), fun m h => ?_⟩
    have hn := hz _ (memN m h)
    simpa [bf] using hn
  obtain ⟨c, hc, ⟨s, hs, hstrict⟩, hsum⟩ := hg Q S ∅ infeasible
  have cP (p) (h : p ∈ P) := hc p (memP p h)
  have cM (m) (h : m ∈ M) := hc (-m) (memN m h)
  let D := ∑ p ∈ P, c p • p
  let C := ∑ m ∈ M, c (-m) • m
  have hsum0 : ∑ s ∈ S, c s • s = 0 := by simpa using hsum
  have hnSum : ∑ n ∈ N, c n • n = -C := by
    dsimp only [N, C]
    rw [Finset.sum_image]
    · simp only [smul_neg, Finset.sum_neg_distrib]
    · intro x _ y _ e
      exact neg_injective e
  change ∑ s ∈ P ∪ N, c s • s = 0 at hsum0
  rw [Finset.sum_union disj, hnSum] at hsum0
  have hDC : D = C := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hsum0)
  have hrow (p) (h : p ∈ P) : DIMC.EF Q F p C ≤ 0 := by
    change efRight Q F hd p (∑ m ∈ M, c (-m) • m) ≤ 0
    rw [map_sum]
    apply Finset.sum_nonpos
    intro m hm'
    rw [map_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (cM m hm') (hcross p h m hm')
  have hpair : DIMC.EF Q F D C ≤ 0 := by
    change efLeft Q F hd C (∑ p ∈ P, c p • p) ≤ 0
    rw [map_sum]
    apply Finset.sum_nonpos
    intro p hp'
    rw [map_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (cP p hp') (hrow p hp')
  have hD : D = 0 := by
    by_contra ne
    have hpos : 0 < bf Q D D := F16.Glue.geometricForm_pos Q.cs D ne
    rw [← hDC] at hpair
    linarith [(hd Q F).2.2.2 D D]
  have hC : C = 0 := hDC.symm.trans hD
  rcases Finset.mem_union.mp hs with hsP | hsN
  · exact hstrict.ne' (weight_zero Q P c hp cP hD s hsP)
  · obtain ⟨m, hm', rfl⟩ := Finset.mem_image.mp hsN
    exact hstrict.ne' (weight_zero Q M (fun m => c (-m)) hm cM hC m hm')

private theorem common_point (hd : DEFM.DEFM_A) (hf : FCT_A) (hg : GOR_A)
    (hh : HHS_A) (q y0 : V) (hout : Out Q q y0) :
    ∃ y ∈ SNV.Yc Q q y0, ∀ g ∈ PY Q Set.univ q y0, epsJ F * bf Q g y < 0 := by
  classical
  let A := FP Q F q y0
  let B := FM Q F q y0 ∪ PY Q Set.univ q y0
  have ap : ∀ a ∈ A, IsPosRoot Q a := fun _ h => h.1.1
  have bp : ∀ b ∈ B, IsPosRoot Q b := by
    intro b hb
    rcases hb with h | h
    · exact h.1.1
    · exact h.1
  have fa : A.Finite := (F70.Ncp.roots_finite Q.cs).subset (fun a ha => (ap a ha).1)
  have fb : B.Finite := (F70.Ncp.roots_finite Q.cs).subset (fun b hb => (bp b hb).1)
  have ns : NSupp Q Set.univ q := by intro g hg i hi; exact (hi trivial).elim
  obtain ⟨z, zp, zm⟩ := separate_roots Q F hd hg fa.toFinset fb.toFinset
    (fun p hp => ap p (fa.mem_toFinset.mp hp)) (fun m hm => bp m (fb.mem_toFinset.mp hm))
    (fun p hp m hm => hh Q F Set.univ q y0 ns hout p (fa.mem_toFinset.mp hp)
      m (fb.mem_toFinset.mp hm))
  let y := epsJ F • z
  have sign (g : V) : epsJ F * bf Q g y = bf Q g z := by
    dsimp only [y, bf]
    rw [map_smul]
    cases F <;> simp [epsJ]
  refine ⟨y, (hf Q F q y0 hout y).2 ⟨?_, ?_⟩, ?_⟩
  · intro d hd'
    rw [sign]
    exact zp d (fa.mem_toFinset.mpr hd')
  · intro d hd'
    rw [sign]
    exact zm d (fb.mem_toFinset.mpr (Or.inl hd'))
  · intro g hg'
    rw [sign]
    exact zm g (fb.mem_toFinset.mpr (Or.inr hg'))

private theorem yc_eq_of_yf_eq {q a b : V} (h : Yf Q q a = Yf Q q b) :
    SNV.Yc Q q a = SNV.Yc Q q b := by
  ext x
  change (⇑x ∈ Yf Q q a) ↔ (⇑x ∈ Yf Q q b)
  rw [h]

private theorem unique_piece (hd : DEFM.DEFM_A) (sg : SGN_A) (hf : FCT_A)
    (hg : GOR_A) (hh : HHS_A) (va : VRA_A) : VEN_A := by
  intro Q F q q2 y0 per out r hr r' hr' hor hor' gp gp'
  obtain ⟨y, hy, hneg⟩ := common_point Q F hd hf hg hh q y0 out
  have piece (b : Q.B →₀ ℝ) (hb : b ∈ SNV.Yc Q q y0) (hob : Out Q q2 b)
      (empty : GP Q F q q2 b = ∅) : Yf Q q2 y = Yf Q q2 b := by
    have hY := yc_eq_of_yf_eq Q (((sg Q q y0 out).2.2.2.1 b hb).2)
    obtain ⟨_, _, transferP, transferM, hit⟩ := (va Q F q).2 q2 per b hob
    have hyb : y ∈ SNV.Yc Q q b := hY.symm ▸ hy
    have hyr : y ∈ SNV.Yc Q q2 b := by
      apply (hf Q F q2 b hob y).2
      constructor
      · intro d h
        rcases (per d).mp h.1 with hq | ⟨hG, _⟩
        · exact (transferP d h hq).2.2 y hyb
        · have impossible : d ∈ GP Q F q q2 b := ⟨h, hG⟩
          rw [empty] at impossible
          exact impossible.elim
      · intro d h
        rcases (per d).mp h.1 with hq | ⟨hG, _⟩
        · exact (transferM d h hq).2.2 y hyb
        · have hd' := hit d (Or.inr h) hG
          apply hneg d
          simpa only [PY, hY] using hd'
    exact ((sg Q q2 b hob).2.2.2.1 y hyr).2
  exact yc_eq_of_yf_eq Q ((piece r hr hor gp).symm.trans (piece r' hr' hor' gp'))

private theorem stabiliser_point (sg : SGN_A) (va : VRA_A) (vb : VRA_B)
    (ca : VCL_A) (cb : VCL_B) (unique : VEN_A) : VEN_B := by
  intro Q q y0 out
  let F := F16.Refl.S
  obtain ⟨q2, per⟩ := (va Q F q).1
  obtain ⟨r, hr, hor, _⟩ := ca Q F q q2 y0 per out y0 (sg Q q y0 out).2.2.1
  obtain ⟨s, hs, hos, empty, _⟩ := cb Q F q q2 y0 per out r hr hor
  obtain ⟨p, _, hp, orth, _⟩ := vb Q F q q2 s per hos
  have hY := yc_eq_of_yf_eq Q (((sg Q q y0 out).2.2.2.1 s hs).2)
  refine ⟨p, hY ▸ hp, ?_⟩
  rintro g hG hpos ⟨w, hw, hwall⟩
  obtain ⟨a, ha, hoa, capture⟩ := ca Q F q q2 y0 per out w hw
  obtain ⟨b, hb, hob, eb, enlarge⟩ := cb Q F q q2 y0 per out a ha hoa
  have eqc := unique Q F q q2 y0 per out b hb s hs hob hos eb empty
  have hbs : b ∈ SNV.Yc Q q2 s := eqc ▸ (sg Q q2 b hob).2.2.1
  have eqf := ((sg Q q2 s hos).2.2.2.1 b hbs).2
  have same : GM Q F q q2 b = GM Q F q q2 s := by
    unfold GM FM NM InCl
    rw [eqf, eqc]
  have mem := enlarge (capture g hG hpos hwall)
  rw [same] at mem
  let L := (F16.CoxeterMatrix.geometricForm Q.M).flip p
  have leKer : Submodule.span ℝ (GM Q F q q2 s) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun d hd => orth d hd)
  exact leKer mem

end HXVENAux

theorem VEN.unitProof_VEN : VEN.UNIT_VEN := by
  intro hd sg hf hg hh _he va vb ca cb
  have unique := HXVENAux.unique_piece hd sg.1 hf hg hh va
  exact ⟨unique, HXVENAux.stabiliser_point sg.1 va vb ca cb unique⟩

section

variable (h : HXU06.CF91) (da : DEFM.DEFM_A) (db : DEFM.DEFM_B) (dc : DEFM.DEFM_C) (dd : DEFM.DEFM_D)

include h da db dc dd

theorem SLALL.wba : HRT.WBA_ALL := WBA.unitProof_WBA h da dd

theorem SLALL.sgn : HRT.SGN_ALL := SGN.unitProof_SGN h (SLALL.wba h da db dc dd)

theorem SLALL.hmv : HRT.HMV_A := HMV.unitProof_HMV (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd)

theorem SLALL.rot : HRT.ROT_A ∧ HRT.ROT_B := ROA.unitProof_ROA h da db dc dd (SLALL.wba h da db dc dd)

theorem SLALL.rotC : HRT.ROT_C := ROC.unitProof_ROC (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd) (SLALL.rot h da db dc dd).1 (SLALL.rot h da db dc dd).2

theorem SLALL.drp : HRT.DRP_A := DRP.unitProof_DRP (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd)

theorem SLALL.trm : HRT.TRM_A := TRM.unitProof_TRM (SLALL.rot h da db dc dd).1

/-- LEMMA H. -/
theorem SLALL.lemmaH : HRT.HHS_A := HHS.unitProof_HHS da db (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd) (SLALL.hmv h da db dc dd) (SLALL.rot h da db dc dd).1 (SLALL.rotC h da db dc dd) (SLALL.drp h da db dc dd) (SLALL.trm h da db dc dd)

/-- LEMMA E. -/
theorem SLALL.lemmaE : HRT.HEQ_A := HEQ.unitProof_HEQ da db (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd) (SLALL.hmv h da db dc dd) (SLALL.rot h da db dc dd).1 (SLALL.rot h da db dc dd).2 (SLALL.rotC h da db dc dd) (SLALL.drp h da db dc dd) (SLALL.trm h da db dc dd) (SLALL.lemmaH h da db dc dd)

theorem SLALL.fct : HRT.FCT_A ∧ HRT.FCT_B := FCT.unitProof_FCT (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd)

theorem SLALL.vra : HRT.VRA_A ∧ HRT.VRA_B ∧ HRT.VRA_C := VRA.unitProof_VRA da (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd) (SLALL.fct h da db dc dd).1 GOR.unitProof_GOR (SLALL.lemmaE h da db dc dd)

theorem SLALL.vcl : HRT.VCL_A ∧ HRT.VCL_B := VCL.unitProof_VCL (SLALL.wba h da db dc dd) (SLALL.sgn h da db dc dd) (SLALL.fct h da db dc dd).1 (SLALL.fct h da db dc dd).2 (SLALL.vra h da db dc dd).1 (SLALL.vra h da db dc dd).2.1 (SLALL.vra h da db dc dd).2.2

/-- VSTAR at every factor and every vector. -/
theorem SLALL.vstar : ∀ Q q, VST.VstarQ Q q := (VEN.unitProof_VEN da (SLALL.sgn h da db dc dd) (SLALL.fct h da db dc dd).1 GOR.unitProof_GOR (SLALL.lemmaH h da db dc dd) (SLALL.lemmaE h da db dc dd) (SLALL.vra h da db dc dd).1 (SLALL.vra h da db dc dd).2.1 (SLALL.vcl h da db dc dd).1 (SLALL.vcl h da db dc dd).2).2

theorem SLALL.star (hv : VST.VST_B) (Q : F18.CoxFactor) : STR.StarAt Q := hv Q (fun q _ => SLALL.vstar h da db dc dd Q q)

end

theorem STF.unitProof_STF : STF.UNIT_STF := by
  intro h Q
  have D := DEFM.unitProof_DEFM
  exact SLALL.star h D.1 D.2.1 D.2.2.1 D.2.2.2.1 (VST.unitProof_VST RSALL.rootSide.2.2 (RSALL.walls h).1 RSALL.faces.1 RSALL.faces.2.1 RSALL.faces.2.2 (RSALL.realised h).1 (RSALL.convex h)).2 Q
