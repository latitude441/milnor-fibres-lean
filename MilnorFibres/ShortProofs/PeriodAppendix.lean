/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LinkedFan
public import Library.MilnorSteps.LocalFan
public import Library.MilnorSteps.WallRoot
public import Library.MilnorSteps.NormalCoordinate
public import Library.MilnorSteps.Tilt
public import Library.MilnorSteps.QuotientSections
public import MilnorFibres.ShortProofs.FlatCoordinates
public import MilnorFibres.ShortProofs.BaseComplements
public import MilnorFibres.ShortProofs.BaseLoops
public import MilnorFibres.ShortProofs.StarProjection

@[expose] public section

/-! # The statements A.1 to A.13, A.16 and A.17 of the appendix on the period map

One theorem for each printed statement of the appendix of "Cluster parking complexes and Milnor fibres of reflection groups". The statements A.14 and A.15 are `PLZ5.vertex_projection` and `PLZ5.height_function` in the module on the projection from the star. The relation "linked" is the one of the doubled cluster fan: `PLZ5.linked_fan`. The doc comment of each theorem has the printed text, a hand proof and a
fidelity statement with all differences. No theorem has a cited hypothesis.
ORDER OF THE PROOFS. The paper proves A.11, A.16 and A.17 before the period theorem. Here the rotation group, A.16 and A.17 are deduced from the period theorem of the library, whose proof does not use them. So there is no circle, but in these places the checked proof is not the printed one.

READER VERDICTS

* `normal_coordinate`: STRONGER than the printed statement A.1: All of the print: admissible coordinate at z with differential pr_V', isomorphism onto the flat functions that vanish on the flat, compatible with continuation along paths and with W'. More: m = 1 and Y = V are allowed. Equivariance is stated for each w that fixes z together with a matching family u; that u exists is a standard fact and is not said in the theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `local_fans`: STRONGER than the printed statement A.5: Both complete simplicial fans with the printed cones as the maximal cones. More: different linked facets give different cones. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `star_lemma`: STRONGER than the printed statement A.6: Parts (1) to (5) are all there for i in I_0 as printed (bijection given by its inverse kappa; blocks, projection formula, brackets, next complement with the same c_e, equivariant link isomorphism). More: m = 1, i in I_1 for the parts that make sense there, converse of the wall statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `wall_roots`: STRONGER than the printed statement A.8: A root b_v exists for each v; independence holds for each choice of vectors with the property, not only for roots. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `mirror_criterion`: STRONGER than the printed statement A.9: Both directions for the stars St(A) and the same two for St'(B). More: each vector with the wall property vanishes at z, not only the root of A.8. 'There are such A and a' is an existence claim in the print too. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `flat_chart`: STRONGER than the printed statement A.10: Existence, uniqueness, real invertible T_A, homeomorphism onto an open set, real and imaginary parts as printed. More: uniqueness without continuity of the other map; inner points of a star are on no mirror. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `tilt_flat`: SAME as the printed statement A.11: All five printed claims, with the weak inequality Im Q >= 0. The rotation group is given as the unique group with the properties that the print proves for rho_t, not as the printed product of shears. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `base_complements`: STRONGER than the printed statement A.12: Both parts with the printed complements and coefficients Gamma_ik. More: m = 1, the same relation for the vectors l, and the base set is an m-cluster. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `full_period_map`: SAME as the printed statement A.13: All printed symmetries and scaling laws, q_j o Psi = Q_j on C with one common scale, and both loop statements (first and second line of (QC)) as homotopies with fixed ends for all small x_j. The loop is given by its defining path; independence of the choice of path is not stated, and the print does not claim it in the proposition. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `complex_structure`: STRONGER than the printed statement A.16: Existence and uniqueness of the complex structure, holomorphic W, rho_t and zeta, antiholomorphic conjugation. More: one global W-equivariant isomorphism with V_C minus 0 that respects the flat charts, which gives the printed local one with equal stabilisers. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `quotient_projective`: SAME as the printed statement A.17: For each flat: a homeomorphism of B(X) with P(X_C), dim X_C = dim X = k, which carries the sections of O(l) over each open set to the homogeneous holomorphic functions of degree l (l = 0 gives the complex structure, l = 1 the hyperplane bundle). B(X) and O(1) are given by functions and sections, as the print defines O(l), not as library manifold and bundle objects. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/


namespace MilnorFibres.PeriodAppendix

open F16 PLZ5

section
open Topology Filter Set
open CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSLINK (em pcs pchi Comps)
open CLSOL (RR)
open CLHREAL (wC)
open Z3Flat
open Z3Sec (YC Zr)
open LINKM (Pts)
attribute [local instance] FUSSLINK.setFin
/-- **Lemma A.1.** PRINTED TEXT. The situation: `Y ≠ V` is a flat, `z ∈ Y_ℂ` a point on no mirror that does not contain `Y`, `W' = W_Y`, `V' = Y^⊥ = ⊕ V_c`. An admissible coordinate at `z` is a `W'`-equivariant holomorphic map `P : B → V'_ℂ` on a neighbourhood `B` of `z` with `P = 0` on `Y_ℂ` and
`b(P(x)) = b(x) u_b(x)` for the roots `b` that vanish on `Y`, where `u_b` has no zeros. The lemma: "In the situation above there is an admissible coordinate `P = (P_c)` at `z` whose differential at `z` is `pr_(V')` and such that `f' ↦ f' ∘ P` is an isomorphism from the local
system of the flat functions of `W'` onto the flat functions of `W` near `z` that vanish on `Y_ℂ`. The isomorphism commutes with `Br(W')`."

HAND PROOF.
(1) THE MAP. The local form of the system (`CXV.form_ex` in the library) gives for each component `c` a holomorphic `p c` with `p c (z) = 0`, differential the projection, `b(p c (x)) = 0` exactly if `b(x) = 0` for the roots `b` of `W_c`, equivariant, and such that `f ∘ p c` is a flat
function of `W` for each flat function `f` of `W_c`.
(2) THE FACTORS (`div_lin`, `fac_ex`). A holomorphic `g` that vanishes on the hyperplane `l = 0` is `l u`: with `l(v) = 1` and `q_r(x) = x - (1 - r) l(x) v` take `u(x) = ∫_0^1 dg(q_r(x))(v) dr`. This is holomorphic in `x`, and `g(x) = g(q_1(x)) - g(q_0(x)) = l(x) u(x)`. For
`g = b ∘ p c`, `v = b` we get `u_b(z) = dg(z)(b) = b(pr b) = 1`.
(3) `P = 0` ON `Y_ℂ`. All roots of `W_c` vanish at `p c (y)`, and they span.
(4) SUMS. At a regular `x` near `z` the germs `∑_c f'_c ∘ p c` are flat functions of `W`. `dP` is onto near `z`, because `dP(z)` is onto. So the gradient of the sum determines each `df'_c`, and a flat function is determined by its gradient at a point: the map is injective (`cp_inj`).
(5) THE SUMS VANISH ON `Y_ℂ` (`cp_van`). Let `F` be flat on the sector `S` and a sum near one point `x`. The property "sum near the point" moves along the connected set `S ∩ ball`. Let `y ∈ Y_ℂ` near `z` and `x_s = y + s (x - y)`. Then `s⁻¹ p c (x_s)` has the limit
`v_c = dp_c(y)(x - y)`, and `b(v_c) = b(x) u_b(y) ≠ 0`, so `v_c` is regular. So for small `s` the points `p c (x_s)` are in one convex cone of regular points round `v_c`, and there `f'_c(s w) = s^(κ_c) f'_c(w)`. So `F(x_s) → 0`. `F` has a limit at `y` along `S` by the lemma on sectors, so
this limit is `0`.
(6) ONTO (`cp_surj`). `dim Y + ∑_c |P c| = n`. By (4) and (5) the gradients at `x` of the sums are a space of dimension `∑_c |P c|` in the space of the gradients of the flat functions that vanish on `Y_ℂ` near `z`. This space has the dimension `codim Y` by the lemma on sectors. So the
two are equal.
(7) CONTINUATION. If `G'_c(t)` are the germs of a continuation along `t ↦ p c (γ(t))`, then `∑_c G'_c(t) ∘ p c` is a continuation along `γ`.
(8) EACH POINT (`conj_std`). The points `Re z + t Im z` are for all but finitely many real `t` on the same mirrors as `z`. Take such a `t` and `g ∈ W` that carries the point to the closed chamber. The roots that vanish there are those with support in the set of the `i` with `α_i = 0`
there. So the mirrors of `g z` are those of a standard parabolic subgroup, and (1) to (7) give the lemma at `g z` (`normal`).
(9) BACK TO `z` (`normal_back`). `g` is an automorphism of `V_ℂ`, of the arrangement and of the system: `f ∘ g` is flat if `f` is flat. A sector at `z` through `x` goes near `z` to the sector at `g z` with the same `e` through `g x` (`sect_act`): both are given by the signs of
`Re(e b)` for the roots that vanish at the point, and `(g b)(g x) = b(x)`. So the limits at the points of the flat correspond (`Zr_back`, `Zr_forth`). A flat function near `x` continues to the whole sector in one way. So all clauses at `g z` for `P` are clauses at `z` for `P ∘ g`.
The steps (1), (5) and (6) are not those of the paper: the paper constructs `P_c` with evaluation maps and the theorem of Hartogs.

FIDELITY.
- `W` is a finite irreducible Coxeter group of any rank, `m ≥ 1` (the paper: `m ≥ 2`), with any two-colouring; the two-colouring is a part of the definition of a flat function in the library and does not matter. No cited theorem.
- `z` is any point of `V_ℂ`; `Y` is the smallest flat with `z ∈ Y_ℂ`, and `YC z` is `Y_ℂ`. "On no mirror that does not contain `Y`" says the same. The paper excludes `Y = V`; here it is allowed and trivial.
- `normal_pt` is the lemma at `z`. `g` and `P` name the group: `W_Y = g⁻¹ (∏_c W_(P c)) g`, where the `P c` are the irreducible components of the diagram without `N`. `V_c` is written with the coordinates of the simple roots `g⁻¹ α_i`, `i ∈ P c`, of `W_c`, so a map to `V'_ℂ` is a family of
  maps to `ℂ^(P c)`. `x ↦ prL (P c) (g x)` is the orthogonal projection to `V_c` in these coordinates. `normal` is the same lemma at `g z`, where `W_Y` is standard.
- "Near `z`" is one ball of radius `R`, but the clauses on the equivariance and on `u_b` hold in some neighbourhood of `z`. The equivariance is for all `w` with `w z = z`, that is for `W_Y`; `u c` is the part of `g w g⁻¹` in `W_(P c)`.
- A flat function of the product group `W'` is a sum of flat functions `f'_c` of the components; the paper uses it in the same way.
- The isomorphism of the local systems is stated for the stalk at each point `x` of each sector `S` at `z`, near `z`: the image is in the flat functions, the unique flat function on `S` with this germ vanishes on `Y_ℂ` near `z` (`Zr`: its limits along `S` at the points of `Y_ℂ` near `z` are
  `0`), the map is injective, and it is onto. Each regular point near `z` is in a sector (`Z3Sec.sec_at` in the library).
- "Commutes with `Br(W')`": it commutes with the continuation along each path of regular points in the ball (last clause), and with the action of `W'` by the equivariance; a loop of `Br(W')` is such a path from `x` to `w x`.
DIFFERENCES. `m = 1` and `Y = V` are allowed (stronger). The isomorphism of local systems is stated for the germs at the points of each sector and for the continuations along paths. The paper fixes a flat `Y` and a general point `z` of it; here `Y` is the smallest flat of a given `z`, which is the same. -/
theorem normal_coordinate {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (z : B → ℂ) :
    ∃ (g : W) (N : Finset B) (r : ℕ) (P : Fin r → Set B), Comps M N P ∧ (∀ b ∈ RR cs, pr M b (wC cs g z) = 0 ↔ ∀ i ∈ N, b i = 0) ∧ NormalPt cs χ m g P z :=
  normal_pt cs hM χ m hm z
end

open FUSSPL VIII11M FLATCHARTS

/-- **Lemma A.5.** PRINTED TEXT. "For a facet `A` the cones `G^(A,B)(ℝ_≥0^B)`, over the facets `B` linked with `A`, are the maximal cones of a complete simplicial fan in `ℝ^A`. For a facet `B` the cones `H^(A,B)(ℝ_≥0^A)`, over the facets `A` linked with `B`, are the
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
DIFFERENCE. One clause more than in the print: different linked facets have different cones. "Linked" is the relation of the fan by `PLZ5.linked_fan`. -/
theorem local_fans {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
      MaxOfFan {T : Set (A → ℝ) | ∃ A', LK χ st m A A' ∧ T = CG χ st m A A'} ∧
      ∀ A' A'', LK χ st m A A' → LK χ st m A A'' → CG χ st m A A' = CG χ st m A A'' → A' = A'') ∧
    ∀ A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
      MaxOfFan {T : Set (A' → ℝ) | ∃ A, LK χ st m A A' ∧ T = CH χ st m A A'} ∧
      ∀ A A'', LK χ st m A A' → LK χ st m A'' A' → CH χ st m A A' = CH χ st m A'' A' → A = A'' :=
  local_fan cs hM χ m hm2 st hst

section
open TUBE (Vx)
open FUSSLINK (em pcs pchi Comps)
attribute [local instance] FUSSLINK.setFin
/-- **Lemma A.6.** PRINTED TEXT. In the setting `a = (0,i)`, `i ∈ I_0`, `W'` the group of the diagram without `i`:
\begin{enumerate}
\item $x$ is compatible with $a$ if and only if $c_0d_x\in V'$.
\item There is a bijection $x\mapsto x'$ from the $m$-labels compatible with $a$ to the disjoint union of the $m$-labels of the $W_c$ such that $d'_{x'}=s_id_x$ and $x'$ is in the block with the same number. It maps $(0,i')$ to $(0,i')$.
\item $l'_{x'}=\pr_{V'}l_x$ and $\bk{x'}{y'}=\bk xy$. The labels $x,y$ are compatible if and only if $x',y'$ are, where labels of different components are compatible.
\item Let $C\ni a$ be an $m$-cluster, $b\in C$, $b\ne a$, and let $b_1$ be the next complement of $b$. Then $b_1'$ is the next complement of $b'$ in $(C\setminus\{a\})'$, with the same $c_e$ for $e\ne a$, and $c_e=0$ if $e'$ and $b'$ are in different components.
\item $[x;y]\mapsto[x';\pr_{V'}y]$ is a $W'$-equivariant isomorphism from the link of $v_i$ onto the complex of $W'$.
\end{enumerate}

HAND PROOF.
(1) `c₁` fixes `ω_i` and `c₀ ω_i = ω_i - α_i`, so `⟨ω_i, c₀ d_x⟩ = ⟨γ ω_i, d_x⟩ = -⟨a|x⟩`. In the window that starts at `a` a label is compatible with `a` if and only if its bracket with `a` is `0` (`weight_test`).
(2) The bijection is given by its inverse `κ_c : x' ↦ x`; it carries the label `(β, k)` of `W_c` to the label `(β, k)` of `W`. Block by block the vectors `c₀ d_x` are, up to the sign of the block, the positive roots, and those of `V'` are the lists of the components (`labels`, `colour_part`, `signed_match`, `root_part`). So `d'_{x'} = s_i d_x` (`reflected`). The first and the last block are checked directly (`ends`).
(3) `s_i l_x = l_x` and `γ' ω_i = ω_i` give `l_x = l'_{x'} + τ ω_i`, that is, the projection formula, and `⟨x'|y'⟩ = ⟨x|y⟩` (fields `lv`, `bk` of `labels`). Brackets of different components are `0` (`cross_zero`). In a component a reversal of the order is inside one block; the sign rule for the two groups then makes both brackets `0`, so the order of pairs with a bracket different from `0` is kept (`ordered_base`, for all lifts `ordered`).
(4) Two different complements are not compatible, so the complements correspond in order, also over the boundary of the window (`walls`, `clusters`). If `c_e > 0`, then `e` has brackets different from `0` with both ends (`active_brackets`), so `e'` is strictly between them (`ordered`). The linear map `L` along the line of `c₀ d_(sh a)` carries the vectors of the two windows to the vectors of the component (`shifted_signed`, `last_direction`, `shifted_match`, `two_windows`). Applied to the relation (`read_wall`, `transport`) and with the independence of the vectors of a cluster (`coordinate`) it gives the same `c_e`, and `0` in the other components (`coefficients`).
(5) The facets that contain `v_i` are the `[C, u]` with `a ∈ C`, `u ∈ W'`; the projection of the other vertices gives each facet of the complex of `W'` once, and it commutes with `W'` (`facets`).
FROM THE LIBRARY: `labels`, `clusters`, `facets`, `walls` are the general statements on the star of a vertex, for both colours of `i`; their proofs are the block, sign and projection arguments of (2), (3), (5). The clauses `ST1`, `DV`, `BKX`, `BLK`, `NEXT` are proved in this module.
DIFFERENCE TO THE PROOF AS PRINTED: `L` is applied in dual form: the coordinates of the window basis `c₀ d_x` that vanish on `c₀ d_(sh a)` are applied to the relation, in place of `L` itself. For a node of the other colour the same step has the direction `α_i`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `m ≥ 1`. `P` is the list of the components of the diagram without `i`. `κ c` is the inverse of `x ↦ x'` on the lifts of the labels, and `τ c x'` is the coefficient of `ω_i` in `l_x`. `ST1` is (1). `LABELS`, `DV`, `BLK` are (2) and (3): the bijection of the labels compatible with `a` with the labels of the components, `d'_(x') = s_i d_x`, the blocks, `(0,i') ↦ (0,i')`, `l_x = l'_(x') + τ ω_i` (the projection formula), the equal brackets, and `x, y` compatible if and only if `x', y'` are, with labels of different components compatible.
`BKX`: brackets of different components are `0`. `CLUSTERS`: the `m`-clusters with `a` correspond one to one to the families of `m`-clusters of the components. `NEXT` with `WALLS` is (4). `FACETS` is (5): the map of the facets is a bijection that commutes with `W'`.
DIFFERENCES. `m = 1` is allowed, and all parts that make sense are given also for a node of the other colour (stronger). The clauses with `c_0` (`ST1`, `DV`, `BKX`) are for `i ∈ I_0`, as in the print. No theorem is cited. -/
theorem star_lemma {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    ∃ (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ), LINKM.LABELS cs χ st m i P s' κ τ ∧ LINKM.CLUSTERS cs χ st m i P s' κ ∧ LINKM.FACETS cs χ st m i P s' κ τ ∧ LINKM.WALLS cs χ st m i P s' κ τ ∧ NEXT cs χ st m i P s' κ ∧ BLK cs χ m P κ ∧
      (χ.colour i = false → ST1 cs χ st m i ∧ DV cs χ m i P κ ∧ BKX cs χ m P κ) :=
  MilnorFibres.WindowStars.star_new cs hM χ m hm st hst i r P hP s' hs
end

/-- **Lemma A.8.** PRINTED TEXT. "Let `A` be a facet and `v ∈ A`. There is a root `b_v` with `⟨b_v, y_e⟩ = 0` for all `e ∈ A ∖ {v}` and `⟨b_v, y_v⟩ ≠ 0`. The roots `b_v`, `v ∈ A`, are independent."

HAND PROOF. Write `A = [C, f]` and `v = [a₀; f l_(a₀)]`. The root `b = f_s d_(a₀)`, `s = t_(a₀)`, has `⟨b, y_e⟩ = ⟨d_(a₀), l_e⟩ = 0` for each other label of `C`, by the compatibility. So the reflection in `b` fixes the other vertices. If
`⟨b, y_v⟩ = 0`, it fixes all vertices of `A`. They span `V`, so the reflection is the identity, a contradiction. If `∑_v x_v b_v = 0`, the pairing with `y_a` gives `x_a ⟨b_a, y_a⟩ = 0`, so `x_a = 0`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. A facet is a set `A` with `A ∈ Fcs`. A vertex is a class of pairs (place, vector); its vector is defined up to a sign. `IsRoot b`: `b = u α_i`. `WallVec A v b`: `b` is orthogonal to the vectors of the vertices of `A` other than `v`, and not to that of `v`. The first clause is the first two printed sentences.
DIFFERENCES. The independence is stated for each family of vectors with the property, not only for roots (stronger). The proof differs from the print, which uses the star of a vertex and an induction. No theorem is cited. -/
theorem wall_roots {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m) :
    (∀ v ∈ A, ∃ b, IsRoot cs b ∧ WallVec M A v b) ∧
    ∀ b : A → (B →₀ ℝ), (∀ v : A, WallVec M A v (b v)) → LinearIndependent ℝ b :=
  wallroot cs hM χ m hm2 st hst A hA

/-- **Lemma A.9.** PRINTED TEXT. "If `A` is at `z`, `a ∈ A ∖ supp ψ(z)` and `Im Q^A(z)_a = 0`, then `z` is on the mirror of the root `b_a` of Lemma A.8. If `z` is on a mirror, there are such `A` and `a`. The same holds for the facets `B` with `z ∈ St'(B)`, `b ∈ B ∖ supp φ(z)` and
`Re Q_(B)(z)_b`."

HAND PROOF. Let `z ∈ τ(A, B)` and `0 = Im Q^A(z)_a = ∑_b G_ab φ_b`. The row `a` of `G` has one sign, so `G_ab = 0` for each `b` in the support of `φ`. So the reflection in `b_a` fixes `ρ_1(e)` for `e ≠ a` and `ρ_2(b)` for `b` in the support of `φ`, and these
vectors span the cone of `z`. So a reflection `w` fixes `z` and all vertices of `A` other than `a`. Let `β` be its root. Then `β` and the given `b_a` are both orthogonal to `y_e`, `e ≠ a`, and `⟨β, y_a⟩ ≠ 0`. So `b_a - t β` is orthogonal to a basis for one number `t`. So
`b_a = t β` and `⟨b_a, z⟩ = t ⟨β, z⟩ = 0`. Conversely let `z` be on the mirror of the root of a reflection `s`. The mirror has the real dimension `2n - 2` and is the union of the cones whose vertices are fixed by `s`. So `z` is in a cone with `n - 1` vertices `A_1` in the first
copy and `n - 1` vertices `B_1` in the second copy. Let `τ(A, B)` be a maximal cone with this face and `A = A_1 ∪ {a}`. For `b ∈ B_1` the pairing of `y_b = ∑ G_eb y_e` with the root gives `G_ab = 0`. So `Im Q^A(z)_a = 0`. The second family is the first one for `ζ z`. The root `b_a` exists by Lemma A.8, because a facet at `z` is a facet.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `Stc A` is `St(A)` and `Std A'` is `St'(A')`; "`A` is at `z`" is `z ∈ Stc A`. `QU A` is `Q^A`, `QL A'` is `Q_(A')`, `psiV z` is `ψ(z)`, `phiV z` is `φ(z)`; "`a` is not in the support" is `psiV z a = 0`. `OnM b z` says `⟨b, p⟩ = 0 = ⟨b, q⟩`, that is, `z` is on the mirror of `b`. Clause 1 is the first printed sentence, clause 2 the second, clauses 3 and 4 the last one.
DIFFERENCE. The conclusion holds for each vector `b_a` with the property of Lemma A.8, and such a root exists; the print fixes one root (stronger). No theorem is cited. -/
theorem mirror_criterion {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    (∀ A, z ∈ Stc χ st m A → ∀ a ∈ A, psiV χ st m z a = 0 → (QU χ st m A z a).im = 0 → (∃ b, IsRoot cs b ∧ WallVec M A a b) ∧ ∀ b, WallVec M A a b → OnM M b z) ∧
    ((∃ b, IsRoot cs b ∧ OnM M b z) → ∃ A, z ∈ Stc χ st m A ∧ ∃ a ∈ A, psiV χ st m z a = 0 ∧ (QU χ st m A z a).im = 0) ∧
    (∀ A', z ∈ Std χ st m A' → ∀ a ∈ A', phiV χ st m z a = 0 → (QL χ st m A' z a).re = 0 → (∃ b, IsRoot cs b ∧ WallVec M A' a b) ∧ ∀ b, WallVec M A' a b → OnM M b z) ∧
    ((∃ b, IsRoot cs b ∧ OnM M b z) → ∃ A', z ∈ Std χ st m A' ∧ ∃ a ∈ A', phiV χ st m z a = 0 ∧ (QL χ st m A' z a).re = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := mirror cs hM χ m hm2 st hst z
  refine ⟨fun A hA a ha e1 e2 => ⟨?_, h1 A hA a ha e1 e2⟩, h2, fun A' hA a ha e1 e2 => ⟨?_, h3 A' hA a ha e1 e2⟩, h4⟩
  · obtain ⟨A', h, -⟩ := hA
    exact (wallroot cs hM χ m hm2 st hst A h.1).1 a ha
  · obtain ⟨A, h, -⟩ := hA
    exact (wallroot cs hM χ m hm2 st hst A' h.2.1).1 a ha

section
open Topology
attribute [local instance] vtop
/-- **Lemma A.10.** PRINTED TEXT. Let $z_0\in\cM^\circ$ and let $A_*$ be a facet at $z_0$. Near $z_0$ there is exactly one continuous map $Q$ with $Q=Q^{A_*}$ on $\St(A_*)$ and $Q=T_AQ^A$ on $\St(A)$, with a real invertible matrix $T_A$, for each facet $A$ at $z_0$. It is a homeomorphism from a neighbourhood of $z_0$ onto an open set of $\C^n$. Its real part depends only on the $\psi$-part of $z$ and its imaginary part only on the $\varphi$-part.

HAND PROOF.
A pair `(A, B)` is incident at `z₀` if the cones of `A` (for `ψ`) and `B` (for `φ`) are linked and contain `z₀` (`At`).
(1) Let `ψ_a(z₀) = 0`, `a ∈ A`. As `z₀` is on no mirror, `Im Q^A_a(z₀) ≠ 0`. This number is the sum of the entries of the row `a` of `G^(A,B)` with the coefficients `φ_b(z₀) ≥ 0`, and the row has one sign; so the sign is the same for all incident partners `B`. So the move of `A` at `a`, with its matrix, is the same for all incident `B`, and the new facet is again incident with each of them (`move`).
(2) Two facets at `z₀` are joined by a chain of moves at a fixed `B`. By (1) there is one matrix for the whole chain and all partners (`transport`). So the incident pairs form a product (`all_pairs`), and `T_A = G^(A_*,B) H^(A,B)` does not depend on `B` (`T_all`). It is invertible (`T_inverse`).
(3) The cones at a point near `z₀` are cones at `z₀` (`near_cones`). On each incident cone `T_A Q^A = G^(A_*,B_*) H^(A,B_*) ψ|_A + i G^(A_*,B) φ|_B` (`psi_part`, `on_cone`). The real part is, up to the invertible real matrix `G^(A_*,B_*)`, the local fan homeomorphism at `B_*` in the coordinates `ψ`; the imaginary part is the one at `A_*` in the coordinates `φ`. So the glued map is a homeomorphism near `z₀` onto an open set (`chart_cont`, `chart_homeo`).
(4) A map of this shape has these matrices: at the fixed `ψ(z₀)` vary `φ` on `B`; the values on the cone determine `T_A G^(A,B)`, so `T_A` (`chart_unique`).
(5) For the fan of `W` the condition "no coordinate at `z₀` is `0`" is Lemma A.9, that is, `z₀` is on no mirror (`flat_at`). A point in the interior of a star is on no mirror (`off_interior`), and there are such points (`off_somewhere`).

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `OnMir z`: `z` is on a mirror. `As` is `A_*`. `T A` is the matrix `T_A`, with the two-sided inverse `S`. `e` is a homeomorphism of an open set with `z₀` in it onto an open set of `ℂ^As`, equal to `Q^As` on `St(As)` and to `T_A Q^A` on `St(A)`, for each facet `A` at `z₀`; the closed stars at `z₀` cover its source. Equal `ψ` gives equal real parts, equal `φ` equal imaginary parts. The last clause is
"exactly one": each map with the printed form near `z₀` is `e` near `z₀`. The first clause is the remark before the lemma: an inner point of a star is on no mirror.
DIFFERENCE. In the uniqueness the other map is not supposed to be continuous and its matrices are not supposed to be invertible (stronger). No theorem is cited. -/
theorem flat_chart {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∀ z₀, ∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m → (∀ a ∈ A, 0 < psiV χ st m z₀ a) → ¬ OnMir cs z₀) ∧
    ∀ z₀, ¬ OnMir cs z₀ → ∀ As, z₀ ∈ Stc χ st m As →
      ∃ T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ,
        (∀ A, z₀ ∈ Stc χ st m A → ∃ S : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ,
          (∀ a' ∈ As, ∑ a ∈ A, T A a' a * S a a' = 1) ∧ (∀ a' ∈ As, ∀ a'' ∈ As, a' ≠ a'' → ∑ a ∈ A, T A a' a * S a a'' = 0) ∧
          (∀ a ∈ A, ∑ a' ∈ As, S a a' * T A a' a = 1) ∧ ∀ a ∈ A, ∀ a₁ ∈ A, a ≠ a₁ → ∑ a' ∈ As, S a a' * T A a' a₁ = 0) ∧
        ∃ e : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (As → ℂ), z₀ ∈ e.source ∧
          (∀ z ∈ e.source, (∃ A, z ∈ Stc χ st m A) ∧ ∀ A, z ∈ Stc χ st m A → z₀ ∈ Stc χ st m A) ∧
          (∀ z ∈ e.source, z ∈ Stc χ st m As → ∀ a' : As, e z a' = QU χ st m As z a') ∧
          (∀ A, z₀ ∈ Stc χ st m A → ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a' : As, e z a' = ∑ a ∈ A, (T A a' a : ℂ) * QU χ st m A z a) ∧
          (∀ z z', psiV χ st m z = psiV χ st m z' → ∀ a' : As, (e z a').re = (e z' a').re) ∧ (∀ z z', phiV χ st m z = phiV χ st m z' → ∀ a' : As, (e z a').im = (e z' a').im) ∧
          ∀ Q' : ((B →₀ ℝ) × (B →₀ ℝ)) → As → ℂ, (∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m As → ∀ a' : As, Q' z a' = QU χ st m As z a') →
            (∀ A, z₀ ∈ Stc χ st m A → ∃ T' : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m A → ∀ a' : As, Q' z a' = ∑ a ∈ A, (T' a' a : ℂ) * QU χ st m A z a) →
            ∀ᶠ z in 𝓝 z₀, Q' z = e z := by
  obtain ⟨-, h2, h3⟩ := (MilnorFibres.FlatCoordinates.flatchart_new cs hM χ m hm2).2 st hst
  refine ⟨h2, fun z₀ hz As hAs => ?_⟩
  obtain ⟨T, t1, t2⟩ := (h3 z₀ hz).2 As hAs
  exact ⟨T, fun A hA => (t1 A hA).2, t2⟩
end

section
open Topology Filter
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Lemma A.11.** PRINTED TEXT. "Let `z ∈ 𝓜`. There is a facet `A` at `z` with `Im Q^A(z)_x ≥ 0` for all `x ∈ A ∖ supp ψ(z)`. For small `ε > 0` let `z₁ = ϱ_(-ε) z` and `A_ε = supp ψ(z₁)`. Then `Q^(A₁)(z₁)_x = 0` for each facet `A₁` at `z₁` and each `x ∈ A₁ ∖ A_ε`. The smallest flat that
contains `z` is spanned by the `y_v`, `v ∈ A_ε`, and has dimension `|A_ε|`. The face `A_ε` is empty only for `z = 0`."

The group `ϱ_t` is defined in the text before the lemma. Its properties there: `ϱ_t` is a one-parameter group of homeomorphisms of `𝓜`; it keeps the mirrors; it commutes with `W` and with the scaling; complex conjugation takes `ϱ_t` to `ϱ_(-t)`; `ϱ_(π/2) = ζ`; and (A.15): if
`e^(it') Q^A(z) ∈ (ℝ_≥0 + iℝ)^A` for all `t'` between `0` and `t`, `|t| < π/2`, then `ϱ_t z ∈ St(A)` and `Q^A(ϱ_t z) = e^(it) Q^A(z)`.

HAND PROOF.
(1) Let `Φ : V_ℂ → V_ℂ` be the period homeomorphism of level `m` (Theorem 3.5) and `κ = 1 + mh/2`. Put `ϱ_τ = Φ ∘ e^(τ/κ) ∘ Φ⁻¹`, `τ ∈ ℂ`. This is a continuous action of `ℂ`, and it commutes with `W`.
(2) Let `z` be in the interior of `St(A)` and let the real parts of `e^(sσ) Q^A(z)` be positive for all `s ∈ [0,1]`. Let `γ(s)` be the point of `St(A)` with `Q^A = e^(sσ) Q^A(z)`. The set of the `s` with `ϱ_(sσ) z = γ(s)` is closed and contains `0`. It is open: `γ(s₀)` is
regular, and near a regular point the flat chart composed with `Φ` is homogeneous of degree `κ`. So the chart has the same value at `ϱ_(sσ) z` and at `γ(s)` for `s` near `s₀`, and the chart is injective. So the set is `[0,1]`. On the closed star replace `Q^A(z)` by
`Q^A(z) + δ u` with one `u` such that all `e^(sσ) u` have positive real part, and let `δ → 0`. For `σ = it`, `|t| < π/2`, take `u = e^(-it/2)`: this is (A.15). For real `σ = log r` take `u = 1`: `ϱ_σ z = r z`, so the group commutes with the scaling. A mirror is the fixed set of a
reflection, so it is kept. `Φ` commutes with the complex conjugation and with `ζ = e^(πi/(mh+2))`, and `iπ/2 = κ πi/(mh+2)`.
(3) Uniqueness. For two such families the set of the `t ≥ 0` with `ϱ_(-s) z = ϱ'_(-s) z` for `s ≤ t` is closed, and it is open to the right by (4) and (A.15) at the point `ϱ_(-s) z`. So the two families agree for negative times, and by the group law for all times.
(4) First claim. Let `z ∈ τ(A₁, D)`. For `t > 0` let `y(t)` be the point of `St'(D)` with `Q_(D)(y(t)) = Q_(D)(z) + t φ(z)`. There is a facet `A` with `y(t) ∈ τ(A, D)` for arbitrarily small `t > 0`, and then `z ∈ τ(A, D)`. From `Q^A = G^(A,D) Q_(D)` we get
`ψ_a(y(t)) = ψ_a(z) + t Im Q^A(z)_a`. This is `≥ 0`, so `Im Q^A(z)_a ≥ 0` if `ψ_a(z) = 0`.
(5) By (A.15) `z₁ ∈ St(A)`, and the real parts at `z₁` are `ψ_x cos ε + Im Q^A(z)_x sin ε`. So for `x ∈ A ∖ A_ε` both `ψ_x(z)` and `Im Q^A(z)_x` are `0`, and `Q^A(z₁)_x = 0`. A change of the facet at such an `x` keeps this property by the formula for the change, and two facets
at `z₁` are joined by such changes. This is the second claim.
(6) A root `b` is `0` at `z` if and only if it is `0` at `z₁`. If so, its reflection fixes `z₁`, so it fixes each `v ∈ A_ε`, and `b` is `0` on `y_v`. For `x ∈ A ∖ A_ε` the root `b_x` of Lemma A.8 is `0` at `z₁` by Lemma A.9, so also at `z`. The `y_v`, `v ∈ A`, are a basis of `V`.
If `u = ∑ c_v y_v` is orthogonal to all roots that are `0` at `z`, then `0 = c_x ⟨b_x, y_x⟩`, so `c_x = 0` for `x ∉ A_ε`. So the smallest flat is the span of the `y_v`, `v ∈ A_ε`, and its dimension is `|A_ε|`. If `A_ε = ∅`, the flat is `0`, and it contains the two parts of `z`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring, and `m ≥ 2`. There is no other hypothesis and no cited theorem. `𝓜 = V_ℂ` is written as the pairs `(z.1, z.2)` of the real and the imaginary part, with the topology of a real vector space of
finite dimension. `Stc A` is `St(A)`, `QU A z` is `Q^A(z)`, `psiV z` is `ψ(z)`; "a facet `A` at `z`" is `z ∈ Stc A`. A vertex `v` is a class of pairs (place, vector), whose vectors are `± y_v`, so `SpanY E` is the span of the `y_v`, `v ∈ E`. `FlatOf z` is the real flat of the vectors
that are orthogonal to each root `b` with `b(z) = 0`. It is contained in each flat whose complexification contains `z`, and its own complexification contains `z`. `E` is `A_ε`.
DIFFERENCES. (a) The paper builds `ϱ_t` from shears. Here a group of rotations is a family with the properties `IsRot` listed above; `rotation` proves that there is exactly one such family, and `tilt` holds for it. That the product of shears of the paper has these properties is not
stated here. (b) The paper also says that `ϱ_t` is holomorphic on the regular part. `IsRot` does not list this, and the lemma does not use it. (c) The order of the proofs: the paper proves the lemma before Theorem 3.5 and uses it there. Here `rotation` uses the theorem on the
period map of the library, whose proof does not use this lemma. So there is no circle, but the proof of the paper in this place is not the one that is checked. `tilt` itself takes the group of rotations as given and does not use the period map.
In this theorem the first clause is the existence and the uniqueness of the group `ϱ_t`, and the second clause is the lemma for it. -/
theorem tilt_flat {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ z : (B →₀ ℝ) × (B →₀ ℝ),
      (∃ A, z ∈ Stc χ st m A ∧ ∀ x ∈ A, psiV χ st m z x = 0 → 0 ≤ (QU χ st m A z x).im) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ E : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (∀ v, v ∈ E ↔ psiV χ st m (ro (-ε) z) v ≠ 0) ∧
        (∀ A₁, ro (-ε) z ∈ Stc χ st m A₁ → ∀ x ∈ A₁, x ∉ E → QU χ st m A₁ (ro (-ε) z) x = 0) ∧
        FlatOf cs z = SpanY E ∧ Module.finrank ℝ (FlatOf cs z) = E.card ∧ (E = ∅ → z = 0) :=
  ⟨rotation cs hM χ m hm2 st hst, fun ro hR z => tilt cs hM χ m hm2 st hst ro hR z⟩
end

section
open FIVEFLIPS PERC
open Classical
/-- **Lemma A.12.** PRINTED TEXT. \begin{enumerate}
\item Let $k\in I_1$ and $b=(-1,k)$. For $0\le j<m$ the previous complement of $b[-j]$ among the complements of $O\setminus\{v_k\}$ is $b[-j-1]$, and the sum in (A.4) is empty. The previous complement of $b[-m]$ is $\sh^{-1}b$, with $c_e=\Gamma_{ik}$ at $e=\sh^{-1}(0,i)$, $i\in I_0$.
\item Let $i\in I_0$. The previous complement of $(0,i)$ is $(-2,i)$, with $c_e=\Gamma_{ik}$ at $e=(-1,k)$, $k\in I_1$. For $0\le j<m$ the previous complement of $(-2,i)[-j]$ is $(-2,i)[-j-1]$, with an empty sum, and $(-2,i)[-m]=\sh^{-1}(0,i)$.
\end{enumerate}

HAND PROOF.
(1) The labels of `O` form an `m`-cluster (`cl_O`); the lifts have the times `kD` and `kD - 1` (`time`). So no fixed lift has a time strictly between `-D` and `-1` (`no_time`); at `-D` there are the places `sh⁻¹(0,i)`, at `-1` the places `(-1,k)` (`at_D`, `at_1`).
(2) Two consecutive complements have a time difference of at most `h`. If no lift of a fixed label is between, the sum in the relation is empty, `d_x + d_y = 0` and `l_x + l_y = 0`, and the uniqueness of a root in `2h` times gives `y = x[1]` (`empty_step`).
(3) From `b = (-1,k)` take `m` steps backwards in `[-D, -1]` (`down`), from `sh⁻¹ a`, `a = (0,i)`, take `m` steps forwards (`climb`); each next or previous complement exists (`prev_ex`, `next_ex`).
(4) The remaining gap in each period has the length two, and all lifts between are the fixed places in the middle. The two sums `d_b + γ d_b = ∑ Γ_ik α_i` and `d_(-2,i) + d_a = -∑ Γ_ik α_k` and the independence of the simple roots give the coefficients `Γ_ik` (`two_step`, `root_inj`).

FIDELITY. A cluster is the set of all lifts of its labels, so `O` is the set of the shifts of the places `(0,i)`, `(-1,k)`, and `O ∖ {v_k}` is `Rem O (-1,k)`. `Prev N b p S e c` says: `p` is the previous complement of `b` for `N`, and `d_p + d_b = ∑ c_i d_(e i)`, `l_p + l_b = ∑ c_i l_(e i)`, `i ∈ S`; the vectors `d_e` of a facet are independent, so the lifts that are not named have the number `0`. `dn`, `up` are `x ↦ x[-1]`, `x ↦ x[1]`; `Γ_ik = -⟨α_i, α_k⟩` is `Gam`; `shk (-1)` is `sh⁻¹`.
Clause 1: `O` is an `m`-cluster. Clause 2 is part (1), clause 3 is part (2) of the lemma, in the order of the print, with `(-2,i)[-m] = sh⁻¹(0,i)` at the end. `W` is any finite irreducible Coxeter group and `m ≥ 1` (print: `m ≥ 2`). The relation is given for the vectors `d` and also for the vectors `l`. No difference in content. No theorem is cited. -/
theorem base_complements {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    IsCl χ st m (OC χ st m) ∧
    (∀ k, χ.colour k = true →
      (∀ j < m, Prev χ st m (Rem χ st m (OC χ st m) (-1, k)) ((dn χ st)^[j] (-1, k)) ((dn χ st)^[j + 1] (-1, k)) ∅ (fun i => (0, i)) 0) ∧
      Prev χ st m (Rem χ st m (OC χ st m) (-1, k)) ((dn χ st)^[m] (-1, k)) (shk χ st m (-1) (-1, k)) (Finset.univ.filter fun i => χ.colour i = false) (fun i => shk χ st m (-1) (0, i)) (fun i => Gam M i k)) ∧
    ∀ i, χ.colour i = false →
      Prev χ st m (Rem χ st m (OC χ st m) (0, i)) (0, i) (-2, i) (Finset.univ.filter fun k => χ.colour k = true) (fun k => (-1, k)) (fun k => Gam M i k) ∧
      (∀ j < m, Prev χ st m (Rem χ st m (OC χ st m) (0, i)) ((dn χ st)^[j] (-2, i)) ((dn χ st)^[j + 1] (-2, i)) ∅ (fun k => (-1, k)) 0) ∧
      (dn χ st)^[m] (-2, i) = shk χ st m (-1) (0, i) :=
  MilnorFibres.BaseComplements.base_new cs hM χ m hm st hst
end

section
open Topology Filter
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
open ODDPLAN (uS)
open CLHREAL (wC)
open Set (Icc)
local notation "I" => unitInterval
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Proposition A.13.** PRINTED TEXT. There is a homeomorphism $\Psi\colon\cM\to\VC$ with $\Psi(0)=0$ and $\Psi(C)=C$ that commutes with $W$, complex conjugation and $\zeta$ and satisfies $\Psi(r^\kappa z)=r\Psi(z)$ for $r>0$ and $\Psi(\varrho_{\kappa t}z)=e^{\ii t}\Psi(z)$ for $t\in\R$. For the functions $q_j$ of Lemma 3.2, scaled suitably, $q_j\circ\Psi=Q_j$ on $C$, with $Q_j$ as in (A.17). If we join $\inter\St(O)$ with $C$ by the paths of the first line of (A.17), then $\Psi$ carries the loops $T_j$ of (A.16) to the loops $T_j$ of (3.3). If we join it with $\zeta^{-m}C$ by the paths of the second line, then $\Psi$ carries them to the images of the loops $T_j$ of (3.3) under the multiplication by $\zeta^{-m}$.

HAND PROOF.
(a) THE MAP. This is in four modules. `LinearModel`: a linear action of `W` on a real space that is homeomorphic to `V` with its action is the geometric representation, by the unit normals and the angles `π/ord(s_i s_j)`. `EvaluationMap`: the evaluation of the functions of weight one, from Lemma A.17 for `X = V`, is linear for `W` and antilinear for the conjugation; the complex extension of the linear model gives `Ψ` with the symmetries.
`ConnectionComparison`: the difference of the connections `Θ` and `Ω` is bounded at the mirrors, extends by Hartogs, and vanishes since it has the degree `-1`; rank one is done by the degree alone. `PeriodMap`: with the local models of Proposition A.16 the transported coordinate functions are flat functions of level `m` (`period_new`). The two scaling rules follow from the action `*` (`fullW`).
(b) THE PATHS. Along the two paths of (A.17) each step changes the sign of a moving coordinate; this gives the phases and the vanishing walls (`base_labels`, `path_sector`, `moving`, `ray_value`, `start_chart`, `end_chart`, `pair_sign`, `chamber_phase`, `phase_value`, `qc_path_new`). So `Q_j = r_j q_j` on `C` and with the factor `i^(-m)` on `ζ^(-m) C`, `r_j > 0`, by Lemma 3.2 (`chamber_value`, `chamber_germ`).
(c) THE SHRINKING LOOP. Fix `x_l > 0`, `l ≠ j`, and let `x_j = δ ↓ 0`. The other coordinates change by `O(δ)`, so the fan loop stays in a given neighbourhood of the limit point, on no mirror, and each continuation has the stated value on the way (`regular_star`, `cross_coeff`, `fan_continuation`, `pairing`, `loopO_new`).
(d) THE IMAGE. The joining path for `x_j = 0` meets the mirror `H_j` only. A continuation of `Q_j` near its image is `α_j^(m+1)` times a unit. On the loop with the straight closing segment the argument of `Q_j` changes by `(m+1)π`, so the argument of `α_j` by `π + o(1)`; the reflected ends make it `π`. This is the positive half turn modulo `s_j` (`hf_normal`, `hf_dj_new`, `regular_turns`), and it is carried along the joining path, for each of the two paths (`carry_turn`, `rotated_chamber`).
(e) THE SCALE. The monodromy formulas (A.16) and (3.3) give one common factor `r_j = r` (`along`, `combination`, `pull_along`, `monodromy_row`, `loop_mono_new`, `common_factor`); it is put into the functions `q_j` (`normalize_wall`).
DIFFERENCES TO THE PROOF AS PRINTED. Lemma A.17 and Proposition A.16 are quoted from `Library/`, as the text quotes them. The extension of the evaluation over `0` is a part of the Lean statement of Lemma A.17. The Lean statement of Proposition A.16 has one global coordinate; `period_of` uses only the local models. The earlier Lean proofs of these two statements take the period theorem of the library, so the order in Lean differs from the print below them, without a circle.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. The first clause: the rotation group `ϱ_t` of the text before Lemma A.11 exists and is unique (`IsRot`). Then there is a homeomorphism `Ψ` with `FullSt`: `Ψ(0) = 0`, `Ψ(C) = C`, it commutes with `W`, the conjugation and `ζ`, the two scaling rules, and in a flat chart it is given by flat functions of level `m`. `p` are functions with the properties of Lemma 3.2 (`PNorm`), `q_l = uS l * p_l`,
and `Q_l = q_l ∘ Ψ` on `C`. For each node `j`, all `x_l > 0`, `l ≠ j`, all small `δ = x_j > 0` and both lines of (A.17) (`σ = false`, `σ = true`) there is a path `γ` of the kind that defines the loop `T_j` of (A.16), such that the image under `Ψ` of "back along the joining path, `γ`, `s_j` of the joining path" is homotopic with fixed ends, in the regular part of `V_ℂ`, to the half turn that defines `T_j` in (3.3), for the
second line multiplied by `ζ^(-m)`.
DIFFERENCES. "Scaled suitably": the common factor is put into the `p_l`, not into `Ψ`. The loops are compared by one explicit path for all small `δ`; that two paths of this kind are homotopic is not stated. `W` is irreducible; for products the paper takes the product of the maps in the text after the proposition. No theorem is cited. -/
theorem full_period_map {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro →
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), FullSt cs χ m st ro Ψ ∧
      (∃ p : B → (B → ℂ) → ℂ, PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p ∧ ∀ z, Cham M z → ∀ l, QC χ m false z l = uS χ m l * p l (vc cs (toVC cs (Ψ z)))) ∧
      ∀ (σ : Bool) (j : B) (x : B → ℝ), (∀ l, l ≠ j → 0 < x l) → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∃ γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ), γ 0 = ZQ χ m σ (Function.update x j δ) 0 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) (γ 0) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧
          (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
          ∃ (a b a' b' : Rg cs) (κ : Path a b) (g : Path a a') (κ' : Path a' b') (h : Path b b'),
            (∀ t : I, (κ t).1 = vc cs (toVC cs (Ψ (ZQ χ m σ (Function.update x j δ) (t * m))))) ∧ (∀ t : I, (g t).1 = vc cs (toVC cs (Ψ (γ (t * ((m + 1) * Real.pi + 1)))))) ∧ (∀ t : I, (κ' t).1 = wC cs (cs.simple j) (κ t).1) ∧
            (∀ t : I, (h t).1 = zq χ m σ • hf M j (vc cs (toVC cs (Ψ (chP M (Function.update x j δ))))) t) ∧ ((κ.symm.trans g).trans κ').Homotopic h :=
  ⟨rotation cs hM χ m hm2 st hst, fun ro hR => MilnorFibres.BaseLoops.full_loops_new cs hM χ m hm2 st hst ro hR⟩
end

section
open Topology Filter LinearAlgebra.Projectivization
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Proposition A.16.** PRINTED TEXT. Proposition A.16 of "Cluster parking complexes and Milnor fibres": "`𝓜 ∖ {0}` has exactly one structure of a complex manifold that extends that of `𝓜°`. The group `W`, the maps `ϱ_t` and `ζ` act on it by holomorphic maps, and complex conjugation by an antiholomorphic map.
Each `z ∈ 𝓜 ∖ {0}` has a neighbourhood that is isomorphic, together with the action of `W_z` and the affine structure of the regular part, to a neighbourhood of a point of `V_ℂ` whose stabiliser is conjugate to `W_z`."

HAND PROOF. Let `Φ : V_ℂ → 𝓜` be the period homeomorphism of level `m` (`MPO.period`) and `u : 𝓜 → ℂ^B` the coordinates of `Φ⁻¹`.
(1) Existence. Let `𝒜` be the set of the charts `c` with `0` not in the source such that `c ∘ u⁻¹` and `u ∘ c⁻¹` are holomorphic. The chart `u` itself, outside of 0, is one of them, so `𝒜` covers `𝓜 ∖ {0}`, its members are holomorphic in each other, and it is maximal.
A flat chart `c` of the regular part is in `𝒜`: near a point `z` there is a frame `G` of flat functions of level `m` at `u(z)`, and `c ∘ u⁻¹ = L G + b`, `G = L' (c ∘ u⁻¹) + b'`, with matrices `L, L'`. The differential of `G` is invertible, so that of `c ∘ u⁻¹` is, and
the inverse function theorem applies.
(2) Actions. In the coordinates `u` the elements of `W` are linear, `ϱ_t` is the multiplication by `e^(it/κ)`, `ζ` is the multiplication by `e^(iπ/(mh+2))`, and the complex conjugation is the complex conjugation.
(3) Uniqueness. Let `𝒜'` be a second structure and `c ∈ 𝒜'`. Then `g = c ∘ u⁻¹` is a homeomorphism between open sets of `ℂ^B`. At a point off the mirrors there is a flat chart, and it is in both structures, so `g` and `g⁻¹` are holomorphic there. The mirrors are
hyperplanes in the coordinates `u`. A continuous map that is holomorphic off finitely many hyperplanes is holomorphic, so `g` is holomorphic. By `inv_hol` `g⁻¹` is holomorphic. So `c ∈ 𝒜`, and by maximality `𝒜' = 𝒜`.
(4) Local model. `u` commutes with `W`, so the stabiliser of `u(z)` is `W_z`, and by (1) the flat charts correspond to the frames of flat functions of level `m`, up to affine maps.

FIDELITY. A structure of a complex manifold on `𝓜 ∖ {0}` is a maximal atlas of homeomorphisms `c` from open subsets of `𝓜 ∖ {0}` onto open subsets of `ℂ^B` with holomorphic changes of charts (`IsCx`). Holomorphic means complex `C¹` on an open set (`ContDiffOn ℂ 1`), which is
the same as holomorphic. "Extends that of `𝓜°`" means that the flat charts of the regular part are in the atlas (`FlatCh`: on each star `St(A)` in its source `c = T_A Q^A` with a real invertible `T_A`, as in Lemma A.10; by Lemma A.10 they cover the regular part).
`ϱ_t` is the rotation of `PLZ5.rotation`. The statement on the local model is proved in a stronger form: one isomorphism `u` of all of `𝓜` onto `V_ℂ` (in coordinates) that commutes with `W`; the stabiliser of `u(z)` is `W_z` itself. The paper proves the proposition by
induction before the period theorem and uses it there; here the order is reversed: the proposition is deduced from the period theorem, whose proof here does not use it. Hypotheses: every finite irreducible `W`, each two-colouring, `m ≥ 2`; no cited hypothesis.
In this theorem the first clause is the existence and the uniqueness of the group `ϱ_t`; `ϱ_t` is holomorphic for this group. DIFFERENCE. One global isomorphism in place of the local ones, with equal stabilisers in place of conjugate ones (stronger). -/
theorem complex_structure {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∃ 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
      IsCx cs χ st m 𝒜 ∧ (∀ 𝒜', IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
      (∀ w, Hol 𝒜 (FUSSRAY.wL cs w)) ∧ (∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ t, Hol 𝒜 (ro t)) ∧ Hol 𝒜 (ze χ m) ∧ AHol 𝒜 (cjL B) ∧
      ∃ u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ), u 0 = 0 ∧ (∀ w z, u (FUSSRAY.wL cs w z) = LINEZ.gC cs w (u z)) ∧
        (∀ c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), c ∈ 𝒜 ↔ (0 : ((B →₀ ℝ) × (B →₀ ℝ))) ∉ c.source ∧ ContDiffOn ℂ 1 (fun x => c (u.symm x)) (u.symm ⁻¹' c.source) ∧ ContDiffOn ℂ 1 (fun y => u (c.symm y)) c.target) ∧
        ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, ∃ G, IsFramem cs χ m G (u z) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : B → ℂ),
          (∀ᶠ x in 𝓝 (u z), c (u.symm x) = L.mulVec (G x) + b) ∧ ∀ᶠ x in 𝓝 (u z), G x = L'.mulVec (c (u.symm x)) + b' := by
  obtain ⟨ro, hR, hu⟩ := rotation cs hM χ m hm2 st hst
  obtain ⟨𝒜, h1, h2, h3, h4, h5⟩ := mfd cs hM χ m hm2 st hst ro hR
  exact ⟨⟨ro, hR, hu⟩, 𝒜, h1, h2, h3, fun ro' h' => by rw [hu ro' h']; exact h4, h5⟩

/-- **Lemma A.17.** PRINTED TEXT. Lemma A.17 of "Cluster parking complexes and Milnor fibres" and the text before it: for `t = α + iβ` put `e^t * z = ϱ_(κβ)(e^(κα) z)`; so `ℂ^*` acts, and the action is free. For a flat `X` of dimension `k ≥ 1`, `X_𝓜` is the fixed set of `W_X` in `𝓜 ∖ {0}`, and `𝓑(X) = X_𝓜 / ℂ^*`; `𝒪(l)` is the line bundle
whose sections are the functions `f` with `f(e^t * z) = e^(lt) f(z)`. The lemma: "`𝓑(X)` is isomorphic to `ℙ^(k-1)`, and `𝒪(1)` is the hyperplane bundle."

HAND PROOF. Let `u : 𝓜 → ℂ^B` be the coordinates of the inverse of the period homeomorphism of level `m`. By `cx_uniq` the complex structure of `𝓜 ∖ {0}` is the one of the coordinates `u`.
(1) `u(ϱ_t z) = e^(it/κ) u(z)` and `u(r z) = r^(1/κ) u(z)`, so `u(e^t * z) = e^t u(z)`. So the action is free on `𝓜 ∖ {0}` modulo `2πiℤ`.
(2) `u` commutes with `W`, and the mirror of a root `b` is the fixed set of its reflection, so `u` maps it onto the hyperplane `b = 0` of `V_ℂ`. So `u` maps `X_𝓜` onto `X_ℂ ∖ {0}`, a complex linear space without 0, of complex dimension `dim_ℝ X = k`, since `X_ℂ = X ⊕ iX`.
(3) So `u` gives a homeomorphism of `X_𝓜 / ℂ^*` onto `(X_ℂ ∖ {0}) / ℂ^* = ℙ(X_ℂ)`.
(4) Let `f` be a holomorphic function on `X_ℂ ∖ {0}` with `f(e^t x) = e^t f(x)`, and `f(0) = 0`. Then `f(cx) = c f(x)` for all `c`, and `|f(x)| ≤ C |x|` by compactness of the sphere. For independent `x, y` the function `t ↦ f(x + ty)` is entire of growth at most 1, so it is
`f(x) + ct` (Liouville), and `f(sx + y) = s f(x) + c` for `s ≠ 0` gives `c = f(y)` as `s → 0`. So `f` is additive, hence linear. Conversely each linear form has weight one.
(5) Let `U` be an open set of `ℙ(X_ℂ)`. The coordinate `u` is a chart of the atlas, so a function on the inverse image of `U` in `X_𝓜` is holomorphic if and only if it is holomorphic in `u` on the cone over `U`, and it has the weight `l` if and only if it is homogeneous of degree `l` (`sections_iff`).

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. The first two clauses: the rotation group and the complex structure `𝒜` of `𝓜 ∖ {0}` exist and are unique (A.11, A.16). `stA t z` is `e^t * z`. The third clause: the action is free modulo `2πiℤ`, so `ℂ^*` acts freely. A flat `X` is given by a set `S` of roots, `XR S = {v : ⟨b, v⟩ = 0, b ∈ S}`; each flat has this form. `XMo S` is `X_𝓜`, `XC S` is `X_ℂ`, of complex dimension
`dim_ℝ X = k`. `Quot (OrbR S)` is `𝓑(X)` with the quotient topology, and `ℙ ℂ (XC S)` is `ℙ^(k-1)`. `e` is the homeomorphism that `u` gives. `SecB l U f`: `f` is a section of `𝒪(l)` over the open set `U` of `𝓑(X)`, as the paper defines it (holomorphic for the atlas `𝒜` on the inverse image of `U`, `f(e^t * z) = e^(lt) f(z)`). `SecP l U F`: `F` is
holomorphic and homogeneous of degree `l` on the cone over `U`, that is, a section of `𝒪(l)` of the projective space, `𝒪(1)` the hyperplane bundle. For `l = 0` the clause says that `e` is an isomorphism of complex manifolds, for `l = 1` that `𝒪(1)` is the hyperplane bundle. The last clause: the global sections of `𝒪(1)` are the linear forms of `X_ℂ`.
DIFFERENCES. `𝓑(X)` is not a manifold object of the library: its complex structure is given by its holomorphic functions on open sets, and a line bundle by its sections on open sets. The proof is not the printed one: it uses the period theorem and Liouville, not the theory of compact complex manifolds. No theorem is cited. -/
theorem quotient_projective {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧ (∃! 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), IsCx cs χ st m 𝒜) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), IsCx cs χ st m 𝒜 →
      (∀ z, z ≠ 0 → ∀ t, stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
      ∀ S : Set (B →₀ ℝ), (∀ b ∈ S, IsRoot cs b) →
        ∃ (u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0), u0 u ∈ 𝒜 ∧ 𝒜 = At0 u ∧ (∀ t z, u (stA χ m ro t z) = Complex.exp t • u z) ∧
          Module.finrank ℂ (XC M S) = Module.finrank ℝ (XR M S) ∧
          (∃ e : Quot (OrbR S χ m ro) ≃ₜ ℙ ℂ (XC M S), (∀ z : XMo M S, e (Quot.mk _ z) = Projectivization.mk ℂ (uX S u h0 hu z).1 (uX S u h0 hu z).2) ∧
            ∀ (l : ℤ) (U : Set (ℙ ℂ (XC M S))), IsOpen U → ∀ f : XMo M S → ℂ, SecB 𝒜 S χ m ro l (e ⁻¹' U) f ↔ SecP l U (exF S u h0 hu f)) ∧
          ∀ f : XMo M S → ℂ, (DifferentiableOn ℂ (exF S u h0 hu f) {0}ᶜ ∧ ∀ (t : ℂ) (z z' : XMo M S), z'.1 = stA χ m ro t z.1 → f z' = Complex.exp t * f z) ↔ ∃ ℓ : XC M S →ₗ[ℂ] ℂ, ∀ z, f z = ℓ (uX S u h0 hu z).1 := by
  obtain ⟨ro, hR, hu⟩ := rotation cs hM χ m hm2 st hst
  obtain ⟨𝒜, h1, h2, -⟩ := mfd cs hM χ m hm2 st hst ro hR
  refine ⟨⟨ro, hR, hu⟩, ⟨𝒜, h1, h2⟩, fun ro' hR' 𝒜' hA' => ⟨(Pk cs hM χ m hm2 st hst ro' hR' 𝒜' hA' ∅ fun b hb => absurd hb (Set.notMem_empty b)).1, fun S hS => ?_⟩⟩
  obtain ⟨-, u, h0, hu, k1, k2, k3, k4, ⟨e, he⟩, k5⟩ := Pk cs hM χ m hm2 st hst ro' hR' 𝒜' hA' S hS
  exact ⟨u, h0, hu, k1, k2, k3, k4, ⟨e, he, fun l U hU f => by rw [k2]; exact sections_iff S χ m ro' u k3 h0 hu he l hU f⟩, k5⟩
end

end MilnorFibres.PeriodAppendix
