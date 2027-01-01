/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ImgFlip
public import Library.MilnorTools.HolFormm

@[expose] public section

/-!
# The period map at the even levels from its parts

The definitions name the properties of the equivariant flat map `Q` of an even level (`IsQ`), its cells (the connected components of the set of the regular points with real `Q`), and the statements of the steps.

HAND PROOF of `plan_closes`. The eight named statements are hypotheses of the theorem.
1. `UNIT_QMAP` gives the map `Q`. `UNIT_CELLS` gives the facts on its cells: they are open convex cones that contain no line, the chamber is a cell, and there is one neighbour at each wall.
2. By strong induction on the rank, the facets of the complex and the cells correspond (`FACECELL`). Rank one is a clause of `UNIT_FACECELL`. In rank at least 2 the smaller ranks give, by `UNIT_LABELS`, for each vertex a bijection from the facets at the vertex to the cells at its ray.
3. The labels of one facet at its different vertices must agree. In rank two this is `UNIT_RANK2`. In rank at least 3 it is `unitProof_ALLAGREE`, from three facts: a flip keeps the agreement (`UNIT_FLIPKEEP`), the belt statement (`UNIT_BELT`), and on the clusters `Far` all labels are the same image of the chamber.
4. With the agreement, `UNIT_FACECELL` gives the correspondence in the given rank.
5. `UNIT_GLUE` makes the period map from the cells, the chamber and the correspondence.

FIDELITY STATEMENT. This is a support file. It states no printed result. The theorem is a reduction to the named hypotheses.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M PERC

open TUBE (Vx Over WallF)

open SOLM (IsSolm)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the degree `d = (m/2) h + 1` of the flat map -/
noncomputable def deg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℕ := m / 2 * χ.order + 1

/-- a real vector as a point of `V_ℂ` (`OBEDGE.re2c`) -/
noncomputable def rc (v : B → ℝ) : B → ℂ := fun i => (v i : ℂ)

/-- the action of `g` on `V_ℂ` (the map `CLHREAL.wC`) -/
noncomputable def wC (cs : CoxeterSystem M W) (g : W) (z : B → ℂ) : B → ℂ := ∑ k, z k • cv (F16.CoxeterSystem.geometricRepresentation cs g (simpleRoot k))

/-- the points on no mirror (`POLYM.Rg`) -/
def Rg (cs : CoxeterSystem M W) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0}

/-- the open chamber -/
def Cham (M : CoxeterMatrix B) : Set (B → ℂ) := {z | ∃ v : B → ℝ, z = rc v ∧ ∀ j, 0 < (pr M (simpleRoot j) (rc v)).re}

/-- the sign `ε_j`: `1` at the colour `0`, `(-1)^(m/2)` at the colour `1` -/
noncomputable def ep {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (j : B) : ℝ := if χ.colour j then (-1) ^ (m / 2) else 1

/-- the tube over a set of real points (`TUBEK.TK`) -/
def TK (K : Set (B → ℝ)) : Set (B → ℂ) := {w | (fun j => (w j).re) ∈ K}

/-- **`Q` is the equivariant flat map of the even level `m`** -/
structure IsQ (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop where
  ana : ∀ z, AnalyticAt ℂ Q z
  hom : ∀ (c : ℂ) z, Q (c • z) = c ^ deg χ m • Q z
  grow : ∃ δ : ℝ, 0 < δ ∧ ∀ z, δ * ‖z‖ ^ deg χ m ≤ ‖Q z‖
  equi : ∀ (g : W) z, Q (wC cs g z) = wC cs g (Q z)
  real : ∀ z, Q (fun i => (starRingEnd ℂ) (z i)) = fun i => (starRingEnd ℂ) (Q z i)
  inv : ∀ z, (fderiv ℂ Q z).IsInvertible ↔ z ∈ Rg cs
  sol : ∀ z₀ ∈ Rg cs, ∀ f, IsSolm cs χ m f z₀ ↔ ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * Q z i
  chm : ∀ z ∈ Cham M, ∀ j, 0 < ep χ m j * (pr M (simpleRoot j) (Q z)).re

/-- the regular points with a real value -/
def Xr (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) : Set (B → ℂ) := {z | z ∈ Rg cs ∧ ∀ i, (Q z i).im = 0}

/-- a cell: a connected component of `Xr` -/
def IsCell (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (Z : Set (B → ℂ)) : Prop := ∃ z ∈ Xr cs Q, Z = connectedComponentIn (Xr cs Q) z

/-- the image of a cell, as a set of real vectors -/
def Kc (Q : (B → ℂ) → B → ℂ) (Z : Set (B → ℂ)) : Set (B → ℝ) := {v | rc v ∈ Q '' Z}

/-- the point `r_1(v)` of a vertex -/
noncomputable def r1 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (v : Vx B) : B → ℂ := vc cs (toVC cs (rv χ m false v))

/-- the open cone on the vectors of the facet `A` over `C`, `x` a list of the labels -/
def Cn (y : ℤ × B → B →₀ ℝ) (x : B → ℤ × B) : Set (B → ℝ) := {u | ∃ c : B → ℝ, (∀ i, 0 < c i) ∧ u = fun j => ∑ i, c i * y (x i) j}

/-- the open face of this cone opposite to the vector number `k` -/
def Fc (y : ℤ × B → B →₀ ℝ) (x : B → ℤ × B) (k : B) : Set (B → ℝ) := {u | ∃ c : B → ℝ, (∀ i, i ≠ k → 0 < c i) ∧ c k = 0 ∧ u = fun j => ∑ i, c i * y (x i) j}

/-- **the half turn of the cell `Z` at the real point `η` in the direction `y` is `Z'`**: for small `a > 0` the point of `Z` over `η + a y` goes, over `η + a e^(-iθ) y`, `0 ≤ θ ≤ π`, to a point of `Z'` over `η - a y` -/
def Half (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (Z Z' : Set (B → ℂ)) (η y : B → ℝ) : Prop :=
  ∃ (a₀ : ℝ) (L : ℝ → ℝ → B → ℂ), 0 < a₀ ∧ ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (Set.Ioo 0 a₀ ×ˢ Set.Icc 0 Real.pi) ∧
    ∀ a ∈ Set.Ioo 0 a₀, L a 0 ∈ Z ∧ L a Real.pi ∈ Z' ∧ ∀ θ ∈ Set.Icc 0 Real.pi, L a θ ∈ Rg cs ∧ Q (L a θ) = rc η + ((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y

/-- **E1 CELLS** (Proposition 2.1; part 3 (b)) -/
def CELLS (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) : Prop := ∀ Z, IsCell cs Q Z →
  IsOpen (Kc Q Z) ∧ Convex ℝ (Kc Q Z) ∧ (Kc Q Z).Nonempty ∧ (∀ r : ℝ, 0 < r → ∀ v ∈ Kc Q Z, r • v ∈ Kc Q Z) ∧ Set.InjOn Q Z ∧
  ∃ G : (B → ℂ) → B → ℂ, ContinuousOn G (closure (TK (Kc Q Z))) ∧ (∀ w ∈ TK (Kc Q Z), AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Q (G w) = w) ∧ (∀ z ∈ Z, G (Q z) = z) ∧ ∀ v ∈ frontier (Kc Q Z), G (rc v) ∉ Rg cs

/-- **E2 NO LINE** (Lemma 2.2; part 3, 3.2 (0)) -/
def NOLINE (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) : Prop := ∀ Z, IsCell cs Q Z → ∀ u : B → ℝ, u ≠ 0 → ∀ v ∈ Kc Q Z, ∃ t : ℝ, v + t • u ∉ Kc Q Z

/-- **E3 CHAMBER** (Lemma 2.4) -/
def CHAMBER (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop := IsCell cs Q (Cham M) ∧ ∀ v, v ∈ Kc Q (Cham M) ↔ ∀ j, 0 < ep χ m j * (pr M (simpleRoot j) (rc v)).re

/-- **E4 ONE WALL, ONE NEIGHBOUR**: the half turn of a cell is the same at all points of an open face of codimension one: if `F` is convex, in the frontier of `K_Z`, spans a hyperplane, and `y` points into `K_Z` at each point of `F`; the first clause: the half turn exists at each such point -/
def ONEWALL (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) : Prop := ∀ Z, IsCell cs Q Z → ∀ (F : Set (B → ℝ)) (l : (B → ℝ) →ₗ[ℝ] ℝ) (y : B → ℝ), Convex ℝ F → F ⊆ {v | l v = 0} → 0 < l y →
  (∀ η ∈ F, ∃ ε > 0, ∀ v, ‖v - η‖ < ε → (v ∈ Kc Q Z ↔ 0 < l v)) → (∀ η ∈ F, ∃ Z₁, IsCell cs Q Z₁ ∧ Half cs Q Z Z₁ η y) ∧ ∀ η ∈ F, ∀ η' ∈ F, ∀ Z₁ Z₂, IsCell cs Q Z₁ → IsCell cs Q Z₂ → Half cs Q Z Z₁ η y → Half cs Q Z Z₂ η' y → Z₁ = Z₂

/-- **E5 LABELS AT A VERTEX** (Lemma 3.2; part 3, 3.1): for each vertex `v` a bijection `lam v` from the facets that contain `v` onto the cells that have `r_1(v)` in the closure -/
def LABELS (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (lam : Vx B → Set (Vx B) → Set (B → ℂ)) : Prop :=
  (∀ A ∈ Fcs χ st m, ∀ v ∈ A, IsCell cs Q (lam v A) ∧ r1 cs χ m v ∈ closure (lam v A)) ∧
  (∀ v ∈ Vtx χ st m, ∀ Z, IsCell cs Q Z → r1 cs χ m v ∈ closure Z → ∃! A, A ∈ Fcs χ st m ∧ v ∈ A ∧ lam v A = Z) ∧
  (∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → ∀ i, ∃ ε > 0, ∀ u : B → ℝ, ‖u - fun j => y (x i) j‖ < ε → (u ∈ Kc Q (lam (cl χ st m (x i) (y (x i))) A) ↔ u ∈ Cn y x)) ∧
  (∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → ∀ i k, i ≠ k → ∀ A' v' c, WallF χ st m A A' (cl χ st m (x k) (y (x k))) v' c → ∀ ε > 0, ∃ η ∈ Fc y x k, ‖η - fun j => y (x i) j‖ < ε ∧
    Half cs Q (lam (cl χ st m (x i) (y (x i))) A) (lam (cl χ st m (x i) (y (x i))) A') η fun j => y (x k) j) ∧
  (∀ s A, Over χ st m A (Far χ st m s (m / 2)) → ∃ (g : W) (c : ℂ), c ≠ 0 ∧ ∀ v ∈ A, lam v A = (fun z => c • wC cs g z) '' Cham M) ∧
  (∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → ∀ i k, i ≠ k → ∀ A' ∈ Fcs χ st m, cl χ st m (x i) (y (x i)) ∈ A' →
    (∀ ε > 0, ∃ a ∈ Set.Ioo 0 ε, ∃ p ∈ closure (lam (cl χ st m (x i) (y (x i))) A), p ∈ closure (lam (cl χ st m (x i) (y (x i))) A') ∧ Q p = rc (fun j => y (x i) j + a * y (x k) j)) → cl χ st m (x k) (y (x k)) ∈ A') ∧
  ∀ Z, IsCell cs Q Z → ∃ v ∈ Vtx χ st m, r1 cs χ m v ∈ closure Z

/-- **E9 RANK TWO** (Proposition 7.1; part 3, 3.8) -/
def RANK2 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop :=
  Fintype.card B = 2 → ∀ lam, LABELS cs χ st m Q lam → ∀ A ∈ Fcs χ st m, Agree lam A

/-- **E10 FACETS AND CELLS** (Lemma 4.3; part 3 (11)): `cel A` is the cell of the facet `A` -/
def FACECELL (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop :=
  ∃ cel : Set (Vx B) → Set (B → ℂ), Set.BijOn cel (Fcs χ st m) {Z | IsCell cs Q Z} ∧
    (∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → Kc Q (cel A) = Cn y x) ∧ (∀ A ∈ Fcs χ st m, ∀ v ∈ Vtx χ st m, r1 cs χ m v ∈ closure (cel A) ↔ v ∈ A) ∧
    (∀ s A, Over χ st m A (Far χ st m s (m / 2)) → ∃ (g : W) (c : ℂ), c ≠ 0 ∧ cel A = (fun z => c • wC cs g z) '' Cham M) ∧
    ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → ∀ k A' v' c, WallF χ st m A A' (cl χ st m (x k) (y (x k))) v' c → ∀ η ∈ Fc y x k, Half cs Q (cel A) (cel A') η fun j => y (x k) j

/-- **E11 THE SECTIONS FIT TOGETHER** (section 9 of PROOF-EVENM; part 3, end): from the cells of the facets and their half turns to the period map -/
def GLUE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop :=
  CELLS cs Q → CHAMBER cs χ m Q → FACECELL cs χ st m Q → HOLM.HolFormm cs χ st m

end Defs

/-- **E0** the equivariant flat map exists -/
def UNIT_QMAP : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m → ∃ Q, IsQ cs χ m Q

/-- **E1 to E4** -/
def UNIT_CELLS : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ Q, IsQ cs χ m Q → CELLS cs Q ∧ NOLINE cs Q ∧ CHAMBER cs χ m Q ∧ ONEWALL cs Q

/-- **E5** by induction on the rank: the period theorem for the irreducible groups of smaller rank is a hypothesis -/
def UNIT_LABELS : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → 2 ≤ Fintype.card B →
  (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W'), IsIrreducible M' → Fintype.card B' < Fintype.card B → ∀ (χ' : Bicolouring cs') (st' : B' → B'),
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs' (Fw χ' χ'.order) (simpleRoot i) = -simpleRoot (st' i)) → ∀ Q', IsQ cs' χ' m Q' → FACECELL cs' χ' st' m Q') →
  ∀ Q, IsQ cs χ m Q → CELLS cs Q → NOLINE cs Q → CHAMBER cs χ m Q → ONEWALL cs Q → ∃ lam, LABELS cs χ st m Q lam

/-- **E6** -/
def UNIT_FLIPKEEP : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ Q, IsQ cs χ m Q → CELLS cs Q → ONEWALL cs Q → ∀ lam, LABELS cs χ st m Q lam → FLIPKEEP χ st m lam

/-- **E7** -/
def UNIT_BELT : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → 3 ≤ Fintype.card B → ∀ Q, IsQ cs χ m Q → CELLS cs Q → NOLINE cs Q → CHAMBER cs χ m Q → ∀ lam, LABELS cs χ st m Q lam → BELT χ st m lam

/-- **E9** -/
def UNIT_RANK2 : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ Q, IsQ cs χ m Q → CELLS cs Q → NOLINE cs Q → CHAMBER cs χ m Q → RANK2 cs χ st m Q

/-- **E10**, rank one and rank at least two -/
def UNIT_FACECELL : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ Q, IsQ cs χ m Q → (Fintype.card B = 1 → CELLS cs Q → NOLINE cs Q → CHAMBER cs χ m Q → FACECELL cs χ st m Q) ∧
    (2 ≤ Fintype.card B → CELLS cs Q → NOLINE cs Q → ONEWALL cs Q → ∀ lam, LABELS cs χ st m Q lam → (∀ A ∈ Fcs χ st m, Agree lam A) → FACECELL cs χ st m Q)

/-- **E11** -/
def UNIT_GLUE : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ Q, IsQ cs χ m Q → GLUE cs χ st m Q

/-- **THE END**: the period theorem at every even level -/
def UNIT_EVEN : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → HOLM.HolFormm cs χ st m

theorem plan_closes (h0 : UNIT_QMAP) (h1 : UNIT_CELLS) (h5 : UNIT_LABELS) (h6 : UNIT_FLIPKEEP) (h7 : UNIT_BELT) (h9 : UNIT_RANK2) (h10 : UNIT_FACECELL) (h11 : UNIT_GLUE) : UNIT_EVEN := by
  have key : ∀ (n : ℕ) (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = n → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ Q, IsQ cs χ m Q → FACECELL cs χ st m Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro B W _ _ M _ _ cs hM hn χ m hm he st hst Q hQ
      obtain ⟨c1, c2, c3, c4⟩ := h1 B W M cs hM χ m hm he Q hQ
      obtain ⟨g1, g2⟩ := h10 B W M cs hM χ m hm he st hst Q hQ
      rcases (show Fintype.card B = 0 ∨ Fintype.card B = 1 ∨ Fintype.card B = 2 ∨ 3 ≤ Fintype.card B by omega) with h | h | h | h
      · exact absurd h (haveI := hM.1; Fintype.card_ne_zero)
      · exact g1 h c1 c2 c3
      · obtain ⟨lam, hl⟩ := h5 B W M cs hM χ m hm he st hst (by omega) (fun B' W' _ _ M' _ _ cs' hM' hc χ' st' hst' Q' hQ' => ih _ (by omega) B' W' M' cs' hM' rfl χ' m hm he st' hst' Q' hQ') Q hQ c1 c2 c3 c4
        exact g2 (by omega) c1 c2 c4 lam hl (h9 B W M cs hM χ m hm he st hst Q hQ c1 c2 c3 h lam hl)
      · obtain ⟨lam, hl⟩ := h5 B W M cs hM χ m hm he st hst (by omega) (fun B' W' _ _ M' _ _ cs' hM' hc χ' st' hst' Q' hQ' => ih _ (by omega) B' W' M' cs' hM' rfl χ' m hm he st' hst' Q' hQ') Q hQ c1 c2 c3 c4
        refine g2 (by omega) c1 c2 c4 lam hl (unitProof_ALLAGREE B W M cs hM χ m hm st hst h (m / 2) (Nat.div_le_self m 2) _ lam (h6 B W M cs hM χ m hm he st hst Q hQ c1 c4 lam hl) (fun s A hA => ?_) (h7 B W M cs hM χ m hm he st hst h Q hQ c1 c2 c3 lam hl))
        obtain ⟨g, c, -, h'⟩ := hl.2.2.2.2.1 s A hA
        exact fun v hv v' hv' => (h' v hv).trans (h' v' hv').symm
  intro B W _ _ M _ _ cs hM χ m hm he st hst
  obtain ⟨Q, hQ⟩ := h0 B W M cs hM χ m hm he
  obtain ⟨c1, c2, c3, c4⟩ := h1 B W M cs hM χ m hm he Q hQ
  exact h11 B W M cs hM χ m hm he st hst Q hQ c1 c3 (key _ B W M cs hM rfl χ m hm he st hst Q hQ)

end EVEN
