/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeClosed
public import Library.MilnorTools.PrevLink

@[expose] public section

/-!
# Lemma A.5: the local fans of a facet

PRINTED TEXT. "For a facet `A` the cones `G^(A,B)(ℝ_≥0^B)`, over the facets `B` linked with `A`, are the maximal cones of a complete simplicial fan in `ℝ^A`. For a facet `B` the cones `H^(A,B)(ℝ_≥0^A)`, over the facets `A` linked with `B`, are the
maximal cones of a complete simplicial fan in `ℝ^B`."

HAND PROOF. (1) `G H = 1` and `H G = 1`, so each cone is simplicial of dimension `n`. (2) Let `B` be linked with `A` and `b ∈ B`. By (F4) there is exactly one other facet `B' = (B ∖ {b}) ∪ {b*}` that is linked with `A`, and the column `b*` of `G^(A,B')` is the
negative of the column `b` of `G^(A,B)` plus a combination of the other columns. So the two cones have a common wall and are on different sides of it. Each wall of a cone is in exactly one other cone. (3) So the number of the cones that contain a point `p` does
not change when `p` crosses a wall away from the faces of codimension two, and it is the same number for all general points. (4) Let all `p_a > 0`, and let `p = G φ` with all `φ_b > 0`. Each row of `G` has one sign, so `G ≥ 0`. Each row of `H` has one sign, and
`H p = φ`, so `H ≥ 0`. A matrix `≥ 0` with an inverse `≥ 0` has exactly one entry that is not `0` in each column. So `d_b = G_ab d_a` with `G_ab > 0`. Both vectors are roots, so `d_b = d_a`. As `0 ≤ t_b - t_a ≤ h`, the two places are equal, and `B = A`. So `p` is in
exactly one cone. (5) So each general point is in exactly one cone: the cones cover the space and their interiors do not meet, and by (2) they are the maximal cones of a complete simplicial fan. (6) The second statement is the first one for the pairs `(R B, A)`,
because `G^(RB,A)_(Rb,a) = -H^(A,B)_(ba)` and `H^(RB,A)_(a,Rb) = -G^(A,B)_(ab)`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring, and `m ≥ 2`. There is no other hypothesis and no cited theorem. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A facet is a set of vertices, a
vertex is the class of the pairs (place, vector) that name it (`Fcs`). `LK A A'` says that `A` and `A'` are facets and are linked; `A'` is the `B` of the print. `CG A A'` is the set of the vectors `G^(A,A') φ` with `φ ≥ 0`, and `CH A A'` is the set of the vectors `H^(A,A') ψ`
with `ψ ≥ 0`. `local_matrices` ties the entries `gV`, `hV` to the relations of (F2): `d_b = ∑_a G_ab d_a` over the lifts `a` with `0 ≤ t_b - t_a ≤ D - 1` and `d_a = ∑_b H_ba d_b` in the same way, and `G H = 1`, `H G = 1`. The print takes the lifts with
`0 ≤ t_b - t_a ≤ h` only; the lifts in a window of `D` times are independent, so the relation is the same and the entries for the other lifts are `0`. "Complete simplicial fan" (`VIII11J.IsCSFan`): a finite set of simplicial cones, with each face of each cone, in which
two cones meet in a common face, and whose union is the space. `MaxOfFan S`: the faces of the cones in `S` are a complete simplicial fan, and `S` is the set of its maximal cones.
DIFFERENCE. One clause more than in the print: different linked facets have different cones.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace PLZ5
open F1 F16 FUSSPL VIII11M FLATCHARTS

/-- `S` is the set of the maximal cones of a complete simplicial fan in the space `E`; the cones of the fan are the faces of the cones in `S` -/
def MaxOfFan {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set (Set E)) : Prop :=
  VIII11J.IsCSFan (FanOf S) ∧ VIII11J.maxC (FanOf S) = S

/-- the map `i ↦ i*` with `F_h α_i = -α_(i*)` exists and is unique -/
theorem star_node {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
    ∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i) :=
  (FIVEFLIPS.unitProof_FIVEFLIPS2 cs hM χ m hm2).1

/-- **Lemma A.5**: the cones `G^(A,A')(ℝ_≥0^A')`, over the facets `A'` linked with `A`, are the maximal cones of a complete simplicial fan in `ℝ^A`; the cones `H^(A,A')(ℝ_≥0^A)`, over the facets `A` linked with `A'`, are the maximal
cones of a complete simplicial fan in `ℝ^A'`. In addition each linked facet has its own cone. -/
theorem local_fan {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
      MaxOfFan {T : Set (A → ℝ) | ∃ A', LK χ st m A A' ∧ T = CG χ st m A A'} ∧
      ∀ A' A'', LK χ st m A A' → LK χ st m A A'' → CG χ st m A A' = CG χ st m A A'' → A' = A'') ∧
    ∀ A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
      MaxOfFan {T : Set (A' → ℝ) | ∃ A, LK χ st m A A' ∧ T = CH χ st m A A'} ∧
      ∀ A A'', LK χ st m A A' → LK χ st m A'' A' → CH χ st m A A' = CH χ st m A'' A' → A = A'' := by
  obtain ⟨-, -, -, h1, h2⟩ := flat1 hM χ hm2 hst
  exact ⟨fun A hA => ⟨⟨(h1 A hA).1, (h1 A hA).2.1⟩, (h1 A hA).2.2.2⟩, fun A' hA => ⟨⟨(h2 A' hA).1, (h2 A' hA).2.1⟩, (h2 A' hA).2.2.2⟩⟩

open Classical in
/-- the matrices of Lemma A.5: `gV` and `hV` have the entries of the matrices `G` and `H` that (F2) defines by `d_b = ∑_a G_ab d_a` and `d_a = ∑_b H_ba d_b` for the lifts with `0 ≤ t_b - t_a ≤ D - 1`, and `G H = 1`, `H G = 1` -/
theorem local_matrices {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∀ C y f A D y' f' A' G K, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → IsG χ m C D G → IsK χ m C D K → ∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 →
      gV χ st m A (cl χ st m a (y a)) (cl χ st m b (y' b)) = G a b ∧ hV χ st m A' (cl χ st m b (y' b)) (cl χ st m a (y a)) = K b a) ∧
    ∀ A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), LK χ st m A A' →
      (∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ A', gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a' = if a = a' then 1 else 0) ∧
      ∀ b ∈ A', ∀ b' ∈ A', ∑ a ∈ A, hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a * gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b' = if b = b' then 1 else 0 :=
  ⟨(flat1 hM χ hm2 hst).2.1, (flat1 hM χ hm2 hst).2.2.1⟩

end PLZ5
