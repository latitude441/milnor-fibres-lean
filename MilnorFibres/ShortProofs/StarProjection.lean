/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LemHBall
public import MilnorFibres.ShortProofs.LoopProjection
public import MilnorFibres.ShortProofs.WindowStars

@[expose] public section

/-! # The projection `P_v` from the star of a vertex: Lemma A.14 and Lemma A.15

`StarData κ τ` is the conclusion of the star lemma A.6 for the correspondence `κ` of the labels and the numbers `τ`. `LinkFacet` is the printed relation "`F = (A ∖ v)'`" for this correspondence, and `IsStarProj` is the printed definition of `P_v`: `Q^((A ∖ v)')(P_v(z)) = Q^A(z)|_(A ∖ v)` for `z ∈ St(A) ∩ St(v)`.
The module proves that the projection of the library is this map, that it is the only one, and it states the two lemmas for it. So the map in both lemmas is the map that the star lemma gives. The last part proves that a positive multiple of a period map is a period map (`hol_smul`), so the common scale of the functions `q_j` is free (`wall_period`).

READER VERDICTS

* `PLZ5.vertex_projection`: STRONGER than the printed statement A.14: Parts (1) to (4) for each choice of the star data, with the rotated chamber point for j in I_1. More: the map is unique on St(v); each fibre meets each value with positive real part exactly once. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `PLZ5.height_function`: STRONGER than the printed statement A.15: h is one-valued (all continuations along all paths in the region give h, and each regular point is reached), W'-invariant and continuous on N_v. More: each small convex open invariant neighbourhood in place of a ball, each admissible section, each period map of W'. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS FANVM EXTENDM HOMEON CONFN ENDN
open TUBE (WallF Vx)
open LINKM (Star ph FACETS LABELS WALLS CLUSTERS Pts)
open FUSSLINK (em pcs pchi Comps)
open Set (Icc)
open CLSOL (RR)
open VTX (US IsSec)
open SOLM (IsSolm)
open BOUNDM (BVm)
open HREALM (IsTurnm)
open ODDPLAN (uS)
open Z3Wall (Tq)
open OBEDGE (tube re2c cCh oCh prR pr_re2c)

attribute [local instance] FUSSLINK.setFin

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **The data of Lemma A.6.** `κ c` sends the places of the component `W_c` of `W'` to the places of `W` (the inverse of `x ↦ x'`), and `τ c x'` is the coefficient of `ω_i` that the projection
onto `V'` forgets. `StarData` is the conclusion of Lemma A.6 for the pair `(κ, τ)`. -/
def StarData (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (s' : ∀ c, P c → P c) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) : Prop :=
  LABELS cs χ st m i P s' κ τ ∧ CLUSTERS cs χ st m i P s' κ ∧ FACETS cs χ st m i P s' κ τ ∧ LINKM.WALLS cs χ st m i P s' κ τ ∧ NEXT cs χ st m i P s' κ ∧ BLK cs χ m P κ ∧
    (χ.colour i = false → ST1 cs χ st m i ∧ DV cs χ m i P κ ∧ BKX cs χ m P κ)

/-- **`F = (A ∖ v)'`**: `F` is a family of facets `F c` of the complexes of the components of `W'`, and the isomorphism of Lemma A.6 (5), read from the complex of `W'` to the link of `v`,
sends `F` to `A ∖ v`; that is, `A` is `v` with the images of the vertices of `F`. -/
def LinkFacet (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (s' : ∀ c, P c → P c) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    (A : Finset (Vx B)) (F : ∀ c, Finset (Vx (P c))) : Prop :=
  (∀ c, (F c : Set (Vx (P c))) ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ (A : Set (Vx B)) = Star χ st m i κ τ (1 : W) fun c => (F c : Set (Vx (P c)))

/-- **The definition of `P_v` in the paper**, for the star data `(κ, τ)`: for `z ∈ St(A) ∩ St(v)` the point `P_v(z)` lies in `St((A ∖ v)')`, and
`Q^((A ∖ v)')(P_v(z)) = Q^A(z)|_(A ∖ v)`, where a vertex of `(A ∖ v)'` is matched with its image `ph κ τ` in `A ∖ v`. -/
def IsStarProj (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (s' : ∀ c, P c → P c) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) : Prop :=
  ∀ z ∈ StV cs χ st m i, ∀ A, z ∈ Stc χ st m A → ∀ F, LinkFacet cs χ st m i P s' κ τ A F →
    ∀ c, Pv z c ∈ Stc (pchi χ (P c)) (s' c) m (F c) ∧ ∀ x ∈ F c, QU (pchi χ (P c)) (s' c) m (F c) (Pv z c) x = QU χ st m A z (ph cs i κ τ 1 c x)

end Defs

section Proj

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hM hst hm2 hP hs hL hF hW in
/-- the link of `v` in a facet, as the list used by the projection -/
theorem link_lnk {A : Finset (Vx B)} (hA : (A : Set (Vx B)) ∈ Fcs χ st m) (hv : LINKM.vt χ st m i (1 : W) ∈ A) :
    LinkFacet cs χ st m i P s' κ τ A fun c => lnk χ hm2 hP hs i κ τ 1 c A := by
  have h := (MilnorFibres.LoopProjection.projW_new cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW).1 A ((mem_Fs hM χ (one_le_two.trans hm2) hst).2 hA) hv
  refine ⟨fun c => (mem_Fs (hP.irr c) (pchi χ (P c)) (one_le_two.trans hm2) (hs c)).1 (h.1 c), Set.ext fun a => ?_⟩
  rw [Finset.mem_coe, h.2 a]
  exact or_congr Iff.rfl (exists_congr fun c => ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩)

include hF in
/-- the family `(A ∖ v)'` is determined by `A` -/
theorem link_uniq {A : Finset (Vx B)} {F F' : ∀ c, Finset (Vx (P c))} (h : LinkFacet cs χ st m i P s' κ τ A F) (h' : LinkFacet cs χ st m i P s' κ τ A F') : F = F' := by
  have := (hF 1).1.injOn (x₁ := fun c => (F c : Set (Vx (P c)))) (x₂ := fun c => (F' c : Set (Vx (P c)))) h.1 h'.1 (h.2.symm.trans h'.2)
  exact funext fun c => Finset.coe_injective (congrFun this c)

include hM hst hm2 in
/-- a facet at a point of `St(v)` contains `v` -/
theorem mem_star {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ StV cs χ st m i) {A : Finset (Vx B)} (hA : z ∈ Stc χ st m A) : (A : Set (Vx B)) ∈ Fcs χ st m ∧ LINKM.vt χ st m i (1 : W) ∈ A := by
  obtain ⟨A', h, h1⟩ := hA
  refine ⟨h.1, ?_⟩
  by_contra hn
  exact absurd (((tau_iff hM χ hm2 hst h z).1 h1).2.1 _ hn) (ne_of_gt hz)

include hL in
/-- **the map of the library is the map of the paper** -/
theorem pz_star : IsStarProj cs χ st m i P s' κ τ fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z := fun z hz A hA F hAF c => by
  obtain ⟨a1, a2⟩ := mem_star hM χ hm2 hst hz hA
  have hE := link_uniq (cs := cs) χ hF hAF (link_lnk hM χ hm2 hst hP hs hL hF hW a1 a2)
  subst hE
  have h := (MilnorFibres.LoopProjection.projW_new cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW).2.2.1 z hz A (by rw [← Stc_eq hM χ hm2 hst]; exact hA)
  obtain ⟨h1, h2, -⟩ := h.2 c
  refine ⟨by rw [Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c)]; exact h1, fun x hx => ?_⟩
  rw [QU_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c), QU_eq hM χ hm2 hst]
  exact h2 x hx

include hM hst hm2 hP hs hL hF hW in
/-- **`P_v` is determined on `St(v)` by its definition** -/
theorem proj_uniq {Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)} (h : IsStarProj cs χ st m i P s' κ τ Pv) : ∀ z ∈ StV cs χ st m i, Pv z = fun c => pz hM χ hm2 hst hP hs hF hW 1 c z := fun z hz => funext fun c => by
  obtain ⟨A, A', hA⟩ := (MP hM χ hm2 hst).at_ex z
  have hz' : z ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', hA⟩
  obtain ⟨a1, a2⟩ := mem_star hM χ hm2 hst hz hz'
  obtain ⟨h1, h2⟩ := h z hz A hz' _ (link_lnk hM χ hm2 hst hP hs hL hF hW a1 a2) c
  have h3 := (MilnorFibres.LoopProjection.projW_new cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW).2.2.1 z hz A ⟨A', hA⟩
  refine (h3.2 c).2.2 _ (by rw [← Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c)]; exact h1) fun x hx => ?_
  rw [← QU_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c), ← QU_eq hM χ hm2 hst]
  exact h2 x hx

end Proj

section A10

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **Lemma A.14.** PRINTED TEXT. \begin{enumerate}
\item $P_v$ is well defined, continuous and $W'$-equivariant. If $P_v(z)\in\St((A\setminus v)')$, then $z\in\St(A)$. So the fibre over a point $p\in\St((A\setminus v)')$ is the set of the points of $\St(A)$ with $Q^A|_{A\setminus v}=Q^{(A\setminus v)'}(p)$ and $Q^A_v\in\R_{>0}+\ii\R$.
\item $z$ is on a mirror of $W$ if and only if $P_v(z)$ is on a mirror of $W'$.
\item $P_v$ induces a homotopy equivalence $\St(v)^\circ/W'\to(\cM')^\circ/W'$, where $^\circ$ means without the mirrors, and carries the loops $T_l$, $l\ne j$, of (A.16) to those of $W'$.
\item Let $\omega_l'$, $l\neq j$, be the dual basis for $W'$, and let $\zeta'$ be multiplication by $e^{\pi\ii/D_c}$ on each $V_c$. For $x_l>0$ we have $P_v(\sum x_l\omega_l)=\sum_{l\ne j}x_l\omega_l'$ if $j\in I_0$, and $P_v(\zeta^{-m}\sum x_l\omega_l)=\zeta'^{-m}\sum_{l\ne j}x_l\omega'_l$ if $j\in I_1$. At these points $Q_l=Q_l'\circ P_v$ for $l\neq j$, with the branches (A.17).
\end{enumerate}

HAND PROOF. (0) THE MAP IS THE PRINTED ONE. Let `(κ, τ)` be data of the star lemma. The isomorphism of its part (5) is a bijection of the facets of the complex of `W'` and the facets through `v`, so `(A ∖ v)'` is one family (`link_uniq`), and it is the list `lnk` with which the library builds its map `pz` (`link_lnk`). `pz(z)` is in the
star of `(A ∖ v)'` and has the coordinates `Q^A(z)|_(A ∖ v)`, for each facet `A` at `z` (`pz_star`): this is the printed definition. A point of a star is determined by its coordinates, so a map with the printed property is equal to `pz` on `St(v)` (`proj_uniq`). The rest is about this map.
(1) As `ψ_v > 0`, all moves at the point are away from `v`. By Lemma A.6 (4), (5) the deletion of `v` keeps the sign test, also for the value `0`, the complements and the other coefficients of the move. So the chains of moves project and lift: all facets at `z` define one point `P_v(z)`, and `P_v(z) ∈ St((A ∖ v)')` gives `z ∈ St(A)` (`pz_at`, `at_of_lnk` of the library; `projW_new`). The closed stars form a finite cover, so `P_v` is continuous (`pz_cont`), and it commutes with `W'` (`pz_n`).
The fibre over `p ∈ St((A ∖ v)')`: `Q^A_v` runs once through the right half plane (`translatedFibre`).
(2) A point is on a mirror if and only if a coordinate is `0`; the coordinates of `P_v(z)` are those of `z` without `Q_v` (`mirrorCriterion`).
(3) In charts `P_v` is the projection that forgets `Q_v`. The coordinates `Q^A_v` of a fibre differ by imaginary translations only. An equivariant section is chosen, the straight contraction of the half planes onto it commutes with `W'`, and it descends to the quotients (`contractFibres`, `descendRetraction`).
The facet `O` goes to `O'`, vertex by vertex (`baseVertex`, `baseChart`). A loop path for `T_l`, `l ≠ j`, keeps `v`; the continuation of a coordinate below, pulled back by `P_v`, is the continuation above (`pullFlat`, `trackIff`, `continuationUnique`), so step by step the path goes to a loop path for `T_l` in the component of `l`, and it is constant in the other components (`projectLoop`, `proj_full_new`).
(4) Take the path of (A.17) that fixes the colour of `j`. The facets on the way are listed by the places of the two colours (`levelWindow`, `levelFacet`, `levelRay`, `levelList`). Each angular step is replaced by its chord: the two lists of a step are linked (`chordLink`), the coefficients interpolate linearly on the chord in this cone, and the deletion of `v` restricts both lists (`restrictPlace`, `restrictVertex`, `restrictedList`, `chordProjection`). So the chord goes to the chord of `W'`. The last chord gives the two points and the values (`chordEnd`, `projectChords`, `chosenCoordinate`, `chamber`).
(5) Loop paths exist for each `l`: in rank one the rotation gives one (`rankOneTurn`), and a loop path of a component is lifted, the other components stay constant, and the coordinate `Q_v` is corrected by a translation (`liftTurn`, `turnInduction`, `loops_exist_new`). The rotation in rank one comes from the library period theorem.
DIFFERENCE TO THE PROOF AS PRINTED. In (3) the print combines local sections by a partition of unity and takes the mean over `W'`. Here one coordinate on all fibres, equal to `Q^A_v` up to an imaginary translation on each fibre, is taken from the library (`fibre`); its level `1` is a section, and it is equivariant, so the mean does not change it.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `P` is the list of the connected components of the diagram without the node `i` (the `j` of the paper), `W_c` the group of `P c`, `𝓜'` the product of the spaces of the components, `v = v_i = [(0,i); ω_i]` or its counterpart for the other colour (`LINKM.vt`). The first clause: the star data exist (Lemma A.6). Then the lemma is stated for EACH choice `(κ, τ)` of the star data: there is a map `Pv` with the printed definition (`IsStarProj`), each map with this definition agrees with it on `St(v)` ("well defined"), and it has the properties (1) to (4). `StV` is `St(v) = {ψ_v > 0}`. `Lk c A` is the part of
`(A ∖ v)'` in the component `c`. `ProjSt` is (1): one solution of the equations, continuous, `W'`-equivariant, the lifting of facets and the description of the fibres; (2): `z` is on a mirror if and only if a component of `P_v(z)` is; the first half of (3): the map of the quotients by `W'` is a homotopy equivalence; (4): the two points and the values
`Q_l = Q'_l ∘ P_v` with the branches (A.17), given by their values. The last three clauses are the loops of (3): `O` goes to `O'`, the interior of `St(O)` goes into that of `St(O')`, and each loop path for `T_l` goes to a loop path for `T_l` in the component of `l` and is constant in the other components.
DIFFERENCES. "Carries the loops `T_l` to those of `W'`" is stated for the paths that define the loops (`IsLoop`); that two such paths for one `l` are homotopic is not stated. `W` is irreducible; `W'` is a product. No theorem is cited. -/
theorem vertex_projection {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    (∃ κ τ, StarData cs χ st m i P s' κ τ) ∧
    ∀ κ τ, StarData cs χ st m i P s' κ τ →
      ∃ (Lk : ∀ c, Finset (Vx B) → Finset (Vx (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)),
        (∀ A : Finset (Vx B), (A : Set (Vx B)) ∈ Fcs χ st m → LINKM.vt χ st m i (1 : W) ∈ A → LinkFacet cs χ st m i P s' κ τ A fun c => Lk c A) ∧
        IsStarProj cs χ st m i P s' κ τ Pv ∧ (∀ Pv', IsStarProj cs χ st m i P s' κ τ Pv' → ∀ z ∈ StV cs χ st m i, Pv' z = Pv z) ∧
        ProjSt cs hM χ m hm2 st hst i r P hP s' hs (ph cs i κ τ 1) Lk Pv ∧
        (∀ c (k : P c), ph cs i κ τ 1 c (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k) = vO cs χ st m k.1) ∧
        (∀ z, Inn χ st m (OF cs χ st m) z → ∀ c, Inn (pchi χ (P c)) (s' c) m (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) (Pv z c)) ∧
        ∀ l, l ≠ i → ∀ γ, IsLoop cs χ st m l γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ StV cs χ st m i ∧ ¬ OnMir cs (γ t)) ∧
          ∀ c, (∀ hc : l ∈ P c, IsLoop (pcs cs (P c)) (pchi χ (P c)) (s' c) m ⟨l, hc⟩ fun t => Pv (γ t) c) ∧ (l ∉ P c → ∀ t ∈ Icc (0 : ℝ) 1, Pv (γ t) c = Pv (γ 0) c) := by
  refine ⟨MilnorFibres.WindowStars.star_new cs hM χ m (one_le_two.trans hm2) st hst i r P hP s' hs, fun κ τ hD => ?_⟩
  obtain ⟨hL, -, hF, hW, -⟩ := hD
  refine ⟨fun c A => lnk χ hm2 hP hs i κ τ 1 c A, fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z, fun A hA hv => link_lnk hM χ hm2 hst hP hs hL hF hW hA hv,
    pz_star hM χ hm2 hst hP hs hL hF hW, fun Pv' h => proj_uniq hM χ hm2 hst hP hs hL hF hW h,
    MilnorFibres.LoopProjection.projW_new cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW,
    MilnorFibres.LoopProjection.baseVertex hM χ hm2 hst hP hs hL, fun z hz c => (MilnorFibres.LoopProjection.baseChart hM χ hm2 hst hP hs hL hF hW hz c).1, fun l hl γ hγ => ?_⟩
  obtain ⟨h₁, h₂⟩ := MilnorFibres.LoopProjection.projectLoop hM χ hm2 hst hP hs hL hF hW hl hγ
  exact ⟨fun t ht => ⟨h₁ t ht, hγ.reg t ht⟩, h₂⟩

end A10

section Scale

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **The functions of the wall lemma, with one free common scale**: `p` has the properties of the functions `p_l` of Lemma 5.3 on the tube of the chamber `C` (for `l` of colour 1 the function `q_l` is `i^m p_l`):
real and positive on `C`, zero on the wall `H_l`, `α_l^(m+1)` times a unit near the open wall, and the monodromy of the half turns. No value is fixed. -/
structure IsWall {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) : Prop where
  bv : ∀ l, BVm cs χ m (tube M) (p l)
  pos : ∀ l, ∀ y ∈ oCh M, (p l (re2c y)).im = 0 ∧ 0 < (p l (re2c y)).re
  zero : ∀ l, ∀ z ∈ closure (tube M), pr M (simpleRoot l) z = 0 → p l z = 0
  loc : ∀ j, ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ), IsOpen N ∧ (∀ x, prR M (simpleRoot j) x = 0 → (∀ k, k ≠ j → 0 < prR M (simpleRoot k) x) → re2c x ∈ N) ∧ AnalyticOnNhd ℂ e N ∧ (∀ z ∈ N, e z ≠ 0) ∧
        ∀ z ∈ N ∩ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z
  turn : ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * p k z) (Tq χ m (fun k z => uS χ m k * p k z) j k)

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {Φ' : VC cs ≃ₜ VC cs}

include hM in
/-- rigidity of the scale: a function on the nodes that agrees across the edges is constant -/
theorem common_factor {a : B → ℝ}
    (edge : ∀ k i, χ.colour k = true → χ.colour i = false → Gam M i k ≠ 0 → a i = a k)
    (i l : B) : a i = a l := by
  have across : ∀ i k, i ≠ k → M i k ≠ 2 → a i = a k := by
    intro i k hik h2
    have hc : χ.colour i ≠ χ.colour k := fun h =>
      h2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hik h)
    have hG : Gam M i k ≠ 0 := by
      have h0 := F16.Glue.coxeterMatrix_ne_zero cs i k
      have h1 : M i k ≠ 1 := fun h => hik ((M.off_diagonal i k).mtr h)
      have h3 : (3 : ℝ) ≤ M i k := by exact_mod_cast (by omega : 3 ≤ M i k)
      rw [gam_cos]
      refine (mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)).ne'
      · have : 0 ≤ Real.pi / M i k := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    cases hci : χ.colour i <;> cases hck : χ.colour k
    · exact absurd (hci.trans hck.symm) hc
    · exact edge k i hck hci hG
    · exact (edge i k hci hck (by rw [gam_symm k i]; exact hG)).symm
    · exact absurd (hci.trans hck.symm) hc
  obtain ⟨w⟩ := hM.2.preconnected i l
  induction w with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨hne, h2⟩ := FUSSLINK.adj_iff.1 e
    exact (across _ _ hne h2).trans ih

theorem toVC_smul (a : ℝ) (e : VC cs) : a • e = toVC cs (a • (toVC cs).symm e) := by rw [map_smul, LinearEquiv.apply_symm_apply]

/-- the multiples of a flat coordinate -/
theorem flatCo_smul {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {A : Set (Vx B)} {x : B → ℤ × B} {z : VC cs} {w : B → ℂ} {a : ℝ} (ha : 0 < a) (h : HOLM.FlatCo cs χ st m C y A x z w) :
    HOLM.FlatCo cs χ st m C y A x (a • z) ((a : ℂ) • w) := by
  obtain ⟨D, y', f', A', x', G, lam, mu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨D, y', f', A', x', G, a • lam, a • mu, h1, h2, h3, h4, fun i => mul_nonneg ha.le (h5 i), fun i => mul_nonneg ha.le (h6 i), ?_, ?_⟩
  · rw [map_smul, h7, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; rfl
  · rw [h8, Matrix.mulVec_smul]
    funext i
    simp only [cx, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **a positive multiple of a period map is a period map** -/
theorem hol_smul (hH : IsHolForm cs χ st m Φ') {a : ℝ} (ha : 0 < a) : ∃ Φ'' : VC cs ≃ₜ VC cs, IsHolForm cs χ st m Φ'' ∧ ∀ e, Φ'' e = a • Φ' e := by
  have ha0 : a ≠ 0 := ha.ne'
  refine ⟨Φ'.trans (Homeomorph.smulOfNeZero a ha0), ⟨?_, fun g e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩, fun e => rfl⟩
  · show a • Φ' _ = _
    rw [hH.1, ← map_smul, smul_zero]
  · show a • Φ' _ = g • (a • Φ' e)
    rw [hH.2.1]
    show _ = toVC cs (CLSTAB.act cs g ((toVC cs).symm (a • Φ' e)))
    rw [map_smul, map_smul, map_smul]; rfl
  · show a • Φ' _ = cj cs (a • Φ' e)
    rw [hH.2.2.1]
    unfold cj
    rw [map_smul, ← map_smul]; congr 1
    exact Prod.ext rfl (by show a • (-_) = -(a • _); rw [smul_neg])
  · show a • Φ' _ = zc cs _ (a • Φ' e)
    rw [hH.2.2.2.1]
    unfold zc
    rw [map_smul, map_smul, map_smul]
  · rw [hH.2.2.2.2.1 e]
    show _ ↔ ((a • Φ' e).2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs (a • Φ' e))).re)
    refine and_congr ?_ (forall_congr' fun j => ?_)
    · show _ ↔ a • (Φ' e).2 = 0
      rw [smul_eq_zero_iff_right ha0]
    · have hv : vc cs (a • Φ' e) = (a : ℂ) • vc cs (Φ' e) := by
        obtain ⟨v, hv⟩ := (toVC cs).surjective (Φ' e)
        rw [← hv, ← map_smul, EXTENDM.vc_smul]; ext i; simp
      rw [hv, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact (mul_pos_iff_of_pos_left ha).symm
  · intro e he C y f A x hA hx ⟨w, hw⟩
    have back : ∀ e' w, HOLM.FlatCo cs χ st m C y A x (a • Φ' e') w → HOLM.FlatCo cs χ st m C y A x (Φ' e') (((a⁻¹ : ℝ) : ℂ) • w) := fun e' w h => by
      have := flatCo_smul χ (inv_pos.2 ha) h
      rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
    obtain ⟨G, g1, g2, g3, g4⟩ := hH.2.2.2.2.2 e he C y f A x hA hx ⟨_, back e w hw⟩
    have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0
    refine ⟨fun z => (a : ℂ) • G z, ?_, fun i => ?_, ?_, fun f hf => ?_⟩
    · filter_upwards [g1] with e' h w hw
      have := h _ (back e' w hw)
      show w = (a : ℂ) • G _
      rw [← this, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0, Complex.ofReal_one, one_smul]
    · simpa using (SOLM.isSol_lin cs χ m (g2 i) (g2 i) (a : ℂ) 0).1
    · have hd : DifferentiableAt ℂ G (vc cs e) := differentiableAt_pi.2 fun i => (g2 i).1.differentiableAt
      rw [show fderiv ℂ (fun z => (a : ℂ) • G z) (vc cs e) = (a : ℂ) • fderiv ℂ G (vc cs e) from (hd.hasFDerivAt.const_smul (a : ℂ)).fderiv]
      obtain ⟨E, hE⟩ := g3
      refine ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 (a : ℂ) hac)).trans E, ?_⟩
      ext v : 1
      show E ((a : ℂ) • v) = (a : ℂ) • fderiv ℂ G (vc cs e) v
      rw [map_smul, ← hE]; rfl
    · obtain ⟨c, hc⟩ := g4 f hf
      refine ⟨fun i => (a : ℂ)⁻¹ * c i, ?_⟩
      filter_upwards [hc] with z hz
      rw [hz]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = (a : ℂ)⁻¹ * c i * ((a : ℂ) * G z i)
      field_simp

include hM hst hm2 in
/-- **one scale**: the functions of the wall lemma, with any common scale, are the flat coordinates of a period map on the chamber -/
theorem wall_period {p : B → (B → ℂ) → ℂ} (hp : IsWall cs χ m p) : ∃ Φ', IsHolForm cs χ st m Φ' ∧ PNorm cs χ m (uM Φ') p := by
  classical
  obtain ⟨Φ₀, hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  have hm : 1 ≤ m := one_le_two.trans hm2
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p₀, -, -, -, -, -, -, p7, -, -⟩ := Z3Wall.lem_wall (m := m) hM χ hm hω
  have wall : ∀ l, ∀ x ∈ cCh M, prR M (simpleRoot l) x = 0 → Tendsto (p l) (𝓝[tube M] re2c x) (𝓝 0) := fun l x hx h => by
    have hc := CLBOUND.re2c_cl cs χ hM hx
    have h1 := (((hp.bv l).2 _ hc).mono subset_closure).tendsto
    rwa [hp.zero l _ hc (by rw [pr_re2c, h]; rfl)] at h1
  have line : ∀ l f, (∀ z ∈ tube M, IsSolm cs χ m f z) → (∀ x ∈ cCh M, prR M (simpleRoot l) x = 0 → Tendsto f (𝓝[tube M] re2c x) (𝓝 0)) → ∃ a : ℂ, ∀ z ∈ tube M, f z = a * p l z := fun l f hf hw => by
    obtain ⟨a, h1⟩ := (p7 l f hf).1 hw
    obtain ⟨b, h2⟩ := (p7 l (p l) (hp.bv l).1).1 (wall l)
    have hb : b ≠ 0 := fun h0 => by
      obtain ⟨y, hy⟩ := och_ne cs hM
      have h3 := (hp.pos l y hy).2
      rw [h2 _ (OBEDGE.re2c_tube.2 hy), h0, zero_mul] at h3
      exact absurd h3 (lt_irrefl _)
    exact ⟨a / b, fun z hz => by rw [h1 z hz, h2 z hz]; field_simp⟩
  choose a a1 a2 using fun l => coord_wall hM χ hm2 hst hH l (p := p l) (hp.pos l) fun f hf hz => line l f hf hz
  obtain ⟨i0⟩ : Nonempty B := hM.1
  have same : ∀ i, a i = a i0 := fun i => common_factor hM χ (a := a) (fun k l hk hl hG => by
    obtain ⟨N, e, n1, n2, n3, n4, n5⟩ := hp.loc k
    exact nb_eq hM χ hm2 hst hH (fun l => (hp.bv l).1) hp.pos a1 a2 hk hl hG (hp.turn k l) n1 n2 n3 n4 n5) i i0
  have hr : 0 < a i0 := a1 i0
  obtain ⟨Φ'', h1, h2⟩ := hol_smul χ hH (inv_pos.2 hr)
  refine ⟨Φ'', h1, hp.bv, hp.pos, hp.zero, hp.loc, hp.turn, fun z hz l => ?_⟩
  have e1 : uM Φ'' z = uM Φ₀ (a i0 • z) := by
    show vcH cs (Φ''.symm (tv cs z)) = vcH cs (Φ₀.symm (tv cs (a i0 • z)))
    congr 1
    rw [Homeomorph.symm_apply_eq, h2, Homeomorph.apply_symm_apply, show tv cs (a i0 • z) = a i0 • tv cs z from map_smul (toVC cs) _ _, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hz' : Cham M (a i0 • z) := ⟨by show a i0 • z.2 = 0; rw [hz.1, smul_zero], fun j => by
    show 0 < ip M (simpleRoot j) (a i0 • z.1); rw [map_smul, smul_eq_mul]; exact mul_pos hr (hz.2 j)⟩
  have h3 := a2 l _ hz'
  rw [e1, same l] at *
  have h4 : (Xc M l (a i0 • z) : ℂ) = (a i0 : ℂ) * Xc M l z := by
    unfold Xc; rw [Prod.smul_fst, map_smul, smul_eq_mul]; push_cast; rfl
  rw [h4] at h3
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h3

end Scale

section A11

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **Lemma A.15.** PRINTED TEXT. The setting: `P̃_v = Ψ' ∘ P_v : St(v) → V'_ℂ`, where `Ψ'` is the map of Proposition A.13 for `W'`; `P` is the admissible coordinate of Lemma A.1 at `z_v`, scaled so that `q_l = q'_l ∘ P`; `s` is its section on a small ball `B'`, `g = q_j ∘ s`. "Let `N_v = {z ∈ St(v) : P̃_v(z) ∈ B'}`. The function `h = Q_j - g ∘ P̃_v`, with the branches given on `C^j`, is
one-valued and `W'`-invariant on `N_v°` and extends continuously to `N_v`."

HAND PROOF. (0) `P_v` is the map of the star lemma: `pz_star`, `proj_uniq`, as in Lemma A.14.
(1) THE SCALE (`wall_period`). Let `p_l` be functions with the properties of Lemma 3.2, with any common factor. Take a period map `Φ`. By the uniqueness in Lemma 3.2 there are `a_l > 0` with `x_l = a_l p_l(Φ⁻¹ x)` on the chamber (`coord_wall`), and the monodromy formula gives `a_l = a` for all `l`, because the diagram is connected (`common_factor`). Then `a⁻¹ Φ` is a period map
(`hol_smul`: a multiple keeps all symmetries, and it maps flat charts to flat charts), and `x_l = p_l((a⁻¹Φ)⁻¹ x)`, because the coordinates `x_l` have degree one.
(2) Near `z_v` we have `P = P̃_v ∘ Ψ⁻¹`, so for `u` near 0 the point `z_u = Ψ⁻¹(s u)` is in `St(v)` and `P̃_v z_u = u`. Put `h z = y(z) - y(z_u)`, `u = P̃_v z`, with the continuous coordinate `y` of the star, `Q^A_v = y + i t_A(P_v)`. So `h` is continuous on `N_v`, the mirrors included.
(3) `y` is `W'`-invariant, `P̃_v` and `s` are equivariant, so `h` is `W'`-invariant. (4) On `C^j`: `Q^A_v(z) - Q^A_v(z_u) = h z`, and `Q^A_v(z_u) = q_j(s u)`.
(5) Along a path `γ` in `N_v°` the continuation `G_t` of `Q_j` keeps the coefficient 1 at `Q_v`. Its transport to `z_u` along the fibre is a flat germ `G'_t`; `H_t = G'_t ∘ Ψ⁻¹ ∘ s` is analytic at `P̃_v(γ t)`, the germs `H_t` are locally constant in `t`, and `h = G_t - H_t ∘ P̃_v`. At `t = 0` `H_0` and `g` are equal at the points of `C'^j`, so they are equal. A continuation is
unique. (6) All clauses pass to each smaller invariant neighbourhood. (7) `P̃_v` and `y` identify the star with `V'_ℂ × {Re y > 0}`, and mirrors correspond. In a convex open set of a complex space two points off finitely many complex hyperplanes are joined by a path off them. So each point of `N_v°` is joined in `N_v°` with `C^j`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `P` is the list of the connected components of the diagram without the node `i` (the `j` of the paper), `W_c` the group of `P c`, `𝓜'` the product of the spaces of the components, `v = v_i = [(0,i); ω_i]` or its counterpart for the other colour (`LINKM.vt`). The lemma is for EACH choice of the star data and the map `P_v` that they define (`IsStarProj`, unique on `St(v)`). `p` is EACH system of functions with the properties of Lemma 3.2 (`IsWall`: real and positive on the chamber, `0` on the wall, `α_l^(m+1)` times a unit near the wall, the monodromy formula; `q_l = i^m p_l` for the second colour); no scale is
fixed. `Φ c` is each period map of `W_c`; the clause with `FullSt` says that it is, in coordinates, a map `Ψ` with the properties of Proposition A.13 for `W_c` other than the clauses on the loops (these are `full_loops_new`, which gives one such map), so the `Φ c` together are `Ψ'`. `p' c` are the functions of `W_c` with `Q'_l = q'_l ∘ Ψ'`. `IsPc` is the admissible coordinate `P` with `q_l = q'_l ∘ P`; `IsSec` is the section with `s(0) = z_v`; both exist. `IsBl` is a convex open `W'`-invariant neighbourhood of 0;
the balls of an invariant norm are such sets. `IsLemH`: `h` is continuous on `N_v`, `W'`-invariant, equal to `Q_j - g ∘ P̃_v` on `C^j`, and along each path in `N_v°` from `C^j` it is the difference of the two continuations. `Reach`: each point of `N_v°` is the end of such a path. So the function is one-valued on `N_v°`, and `h` is its continuous extension.
DIFFERENCES. "Small ball" is "each small convex open invariant neighbourhood" (stronger). The print asks for a section with values in `z_v + V'_ℂ`; here each equivariant holomorphic section is allowed (stronger). The scale of the `p' c` is fixed by `Ψ'`, as in the print. The proof is not the printed one: it needs no induction and no generators of the braid group. No theorem is cited. -/
theorem height_function {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    (∃ κ τ, StarData cs χ st m i P s' κ τ) ∧ (∃ p, IsWall cs χ m p) ∧ (∀ c, ∃ Φ, IsHolForm (pcs cs (P c)) (pchi χ (P c)) (s' c) m Φ) ∧
    ∀ κ τ, StarData cs χ st m i P s' κ τ → ∃ Pv, IsStarProj cs χ st m i P s' κ τ Pv ∧ (∀ Pv', IsStarProj cs χ st m i P s' κ τ Pv' → ∀ z ∈ StV cs χ st m i, Pv' z = Pv z) ∧
      ∀ p, IsWall cs χ m p → ∀ Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c)), (∀ c, IsHolForm (pcs cs (P c)) (pchi χ (P c)) (s' c) m (Φ c)) →
        (∀ c, ∀ ro, IsRot (pcs cs (P c)) (pchi χ (P c)) (s' c) m ro → ∃ Ψ : ((P c →₀ ℝ) × (P c →₀ ℝ)) ≃ₜ ((P c →₀ ℝ) × (P c →₀ ℝ)),
          FullSt (pcs cs (P c)) (pchi χ (P c)) m (s' c) ro Ψ ∧ ∀ z, vc (pcs cs (P c)) (toVC (pcs cs (P c)) (Ψ z)) = uM (Φ c) z) ∧
        (∀ c, ∃ p', PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) p') ∧
        ∀ p', (∀ c, PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) (p' c)) →
          (∃ t P0, IsPc cs χ m i P p p' t P0) ∧ ∀ t P0, IsPc cs χ m i P p p' t P0 →
            (∃ s, IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s) ∧
            ∀ s, IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s → ∃ (B0 : Set (US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ), IsBl cs B0 ∧
              ∀ B' ⊆ B0, IsBl cs B' → IsLemH cs χ st m i Φ Pv p P0 s B' h ∧ Reach cs χ st m i Φ Pv B' := by
  have hm : 1 ≤ m := one_le_two.trans hm2
  refine ⟨MilnorFibres.WindowStars.star_new cs hM χ m hm st hst i r P hP s' hs, ?_, fun c => MPO.period _ _ _ (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm2 (s' c) (hs c), fun κ τ hD => ?_⟩
  · obtain ⟨Φ₀, hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
    obtain ⟨p, h⟩ := pnorm_ex hM χ hm2 hst hH
    exact ⟨p, h.bv, h.pos, h.zero, h.loc, h.turn⟩
  obtain ⟨hL, -, hF, hW, -⟩ := hD
  refine ⟨fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z, pz_star hM χ hm2 hst hP hs hL hF hW, fun Pv' h => proj_uniq hM χ hm2 hst hP hs hL hF hW h, fun p hw Φ hΦ => ?_⟩
  obtain ⟨Φ', hH, hp⟩ := wall_period hM χ hm2 hst hw
  refine ⟨fun c ro hR => (fullW _ (hP.irr c) (pchi χ (P c)) m hm2 (s' c) (hs c) ro hR (hΦ c)).imp fun Ψ h => ⟨h.2, h.1⟩, fun c => pnorm_ex (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c), fun p' hp' => ⟨pc_ex hM χ hm hP hp.wf fun c => (hp' c).wf, fun t P0 hQ => ⟨ps_ex hM χ hP hQ, fun s hξ => ?_⟩⟩⟩
  obtain ⟨N, h, H⟩ := lem_h_pz hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hQ hξ
  obtain ⟨B0, hB, hBN⟩ := bl_ex (cs := cs) H.nb.1 H.nb.2.1
  exact ⟨B0, h, hB, fun B' h1 h2 => ⟨mono_h hM χ hm2 hst hP hs hF hW hΦ H h2 (h1.trans hBN), reach hM χ hm2 hst hP hs hL hF hW hΦ hp' h2⟩⟩

end A11

end PLZ5
