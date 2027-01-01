/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.InnConst
public import Library.MilnorSteps.LoopsExist
public import Library.MilnorSteps.QuoHty

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma A.14

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

Since $\psi_v>0$, changes avoid $v$. By Lemma A.6 (4)--(5), deleting $v$ preserves the sign test including zero, complements and retained coefficients in (A.11). Thus chains (A.12) project and lift. This gives (1) by equivariance of the charts and finite closed pasting, and (2) by Lemma A.9.

In corresponding charts of Lemma A.10 we have coordinate projection. As fibre coordinates differ only by imaginary translations, local sections combine by partition of unity and $W'$-averaging into an equivariant section. Straight contraction onto it descends to the quotient.

By Lemma A.6 (2), (5), $O$ projects to $O'$, with $\pr_{V'}\omega_l=\omega_l'$. The $T_l$ construction for $l\ne j$ retains $v$ and projects stepwise, proving (3). For (4) use the path of (A.17) fixing the colour of $j$. Replace each angular step in both systems by its chord, homotopically inside the respective $\mathcal C$. The same empty-sum complements occur, and the retained chart coordinates agree at both endpoints of each step. They interpolate linearly on each chord in its cone, giving the projected path and the stated continuations.

The same proof step by step, with the names of the Lean lemmas:

(1) As `ψ_v > 0`, all moves at the point are away from `v`. By Lemma A.6 (4), (5) the deletion of `v` keeps the sign test, also for the value `0`, the complements and the other coefficients of the move. So the chains of moves project and lift: all facets at `z` define one point `P_v(z)`, and `P_v(z) ∈ St((A ∖ v)')` gives `z ∈ St(A)` (`pz_at`, `at_of_lnk` of the library; `projW_new`). The closed stars form a finite cover, so `P_v` is continuous (`pz_cont`), and it commutes with `W'` (`pz_n`).
The fibre over `p ∈ St((A ∖ v)')`: `Q^A_v` runs once through the right half plane (`translatedFibre`).
(2) A point is on a mirror if and only if a coordinate is `0`; the coordinates of `P_v(z)` are those of `z` without `Q_v` (`mirrorCriterion`).
(3) In charts `P_v` is the projection that forgets `Q_v`. The coordinates `Q^A_v` of a fibre differ by imaginary translations only. An equivariant section is chosen, the straight contraction of the half planes onto it commutes with `W'`, and it descends to the quotients (`contractFibres`, `descendRetraction`).
The facet `O` goes to `O'`, vertex by vertex (`baseVertex`, `baseChart`). A loop path for `T_l`, `l ≠ j`, keeps `v`; the continuation of a coordinate below, pulled back by `P_v`, is the continuation above (`pullFlat`, `trackIff`, `continuationUnique`), so step by step the path goes to a loop path for `T_l` in the component of `l`, and it is constant in the other components (`projectLoop`, `proj_full_new`).
(4) Take the path of (A.17) that fixes the colour of `j`. The facets on the way are listed by the places of the two colours (`levelWindow`, `levelFacet`, `levelRay`, `levelList`). Each angular step is replaced by its chord: the two lists of a step are linked (`chordLink`), the coefficients interpolate linearly on the chord in this cone, and the deletion of `v` restricts both lists (`restrictPlace`, `restrictVertex`, `restrictedList`, `chordProjection`). So the chord goes to the chord of `W'`. The last chord gives the two points and the values (`chordEnd`, `projectChords`, `chosenCoordinate`, `chamber`).
(5) Loop paths exist for each `l`: in rank one the rotation gives one (`rankOneTurn`), and a loop path of a component is lifted, the other components stay constant, and the coordinate `Q_v` is corrected by a translation (`liftTurn`, `turnInduction`, `loops_exist_new`). The rotation in rank one comes from the library period theorem.
DIFFERENCE TO THE PROOF AS PRINTED. In (3) the print combines local sections by a partition of unity and takes the mean over `W'`. Here one coordinate on all fibres, equal to `Q^A_v` up to an imaginary translation on each fibre, is taken from the library (`fibre`); its level `1` is a section, and it is equivariant, so the mean does not change it.

FIDELITY STATEMENT

The statement of the paper:

\begin{enumerate}
\item $P_v$ is well defined, continuous and $W'$-equivariant. If $P_v(z)\in\St((A\setminus v)')$, then $z\in\St(A)$. So the fibre over a point $p\in\St((A\setminus v)')$ is the set of the points of $\St(A)$ with $Q^A|_{A\setminus v}=Q^{(A\setminus v)'}(p)$ and $Q^A_v\in\R_{>0}+\ii\R$.
\item $z$ is on a mirror of $W$ if and only if $P_v(z)$ is on a mirror of $W'$.
\item $P_v$ induces a homotopy equivalence $\St(v)^\circ/W'\to(\cM')^\circ/W'$, where $^\circ$ means without the mirrors, and carries the loops $T_l$, $l\ne j$, of (A.16) to those of $W'$.
\item Let $\omega_l'$, $l\neq j$, be the dual basis for $W'$, and let $\zeta'$ be multiplication by $e^{\pi\ii/D_c}$ on each $V_c$. For $x_l>0$ we have $P_v(\sum x_l\omega_l)=\sum_{l\ne j}x_l\omega_l'$ if $j\in I_0$, and $P_v(\zeta^{-m}\sum x_l\omega_l)=\zeta'^{-m}\sum_{l\ne j}x_l\omega'_l$ if $j\in I_1$. At these points $Q_l=Q_l'\circ P_v$ for $l\neq j$, with the branches (A.17).
\end{enumerate}

The Lean statement:

`P` lists the components of `I ∖ {i}`, `i` is the `j` of the paper, `𝓜'` is the product over the components; `v = [v_i; ω_i]`, as in the paper. `projW_new` is `ProjSt`: (1) `P_v` is the one solution of the equations `Q^(A ∖ v)'(P_v(z)) = Q^A(z)|_(A ∖ v)`, continuous, equivariant, with the description of the fibres; (2) `z` is on a mirror if and only if a component of `P_v(z)` is; (3) the map of the quotients by `W'` is a homotopy equivalence; (4) the two points and the values `Q_l = Q'_l ∘ P_v` with the branches `QC` of (A.17), given by their values.
`proj_full_new` adds the loops: `P_v` carries `O` to `O'`, the interior of `St(O)` into that of `St(O')`, and each loop path for `T_l`, `l ≠ j` (`IsLoop`), to a loop path for `T_l` in the component of `l`, constant in the others, on no mirror and with `ψ_v > 0` on the way. `loops_exist_new`: loop paths exist.
`IsLoop l γ`: `γ` starts in the interior of `St(O)`, `Q_l` turns by `(m+1)π`, the other coordinates of the first chart stay, all facets on the way contain `O ∖ {v_l}`, no point is on a mirror, the end is in the interior of `St(s_l O)`. It does not say that two loop paths are homotopic. `W` is irreducible, `m ≥ 2`; the print takes products for reducible groups. No theorem is cited.
-/
namespace MilnorFibres.LoopProjection
set_option maxHeartbeats 2000000

open Topology Filter
open PLZ5
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS FANVM EXTENDM HOMEON CONFN ENDN
open TUBE (WallF Vx)
open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)
open FUSSLINK (em pcs pchi Comps)
open Set (Icc)
attribute [local instance] FUSSLINK.setFin

section Cones
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E]
variable {D : PM X E}

/- Evaluate a ray sum in any linked cone, including its boundary. -/
theorem coneCoordinates {I : Type} [Fintype I] [DecidableEq I]
    {A C : Finset X} {v w : I → X}
    (hl : D.lk A C) (hv : STARM.Lst A v) (hw : STARM.Lst C w)
    (a b : I → ℝ) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) :
    let z := ∑ l, a l • D.r1 (v l) + ∑ l, b l • D.r2 (w l)
    D.At z A C ∧ (∀ l, D.psi z (v l) = a l) ∧ ∀ l, D.phi z (w l) = b l := by
  obtain ⟨z, hz, hp, hq⟩ := STARM.pt_ex (P := D) hl hv hw ha hb
  have he := hz.eq
  rw [hv.sum, hw.sum] at he
  simp only [hp, hq] at he
  dsimp only
  rw [← he]
  exact ⟨hz, hp, hq⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type}
variable [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]
variable {D' : ∀ c, PM (X' c) (E' c)} {u : X}
variable {φ : ∀ c, Finset X → Finset (X' c)} {e : ∀ c, X' c → X}

/- Equality of the two lists of retained real coefficients suffices
for equality of the complex coordinates, even in a mixed cone. -/
theorem restrictCone (L : LnkF D D' u φ e) {A C : Finset X} {z : E}
    (hz : D.At z A C) (hu : u ∈ A) (hu' : u ∈ C) (c : ι) {q : E' c}
    (hq : (D' c).At q (φ c A) (φ c C))
    (hp : ∀ x ∈ φ c A, (D' c).psi q x = D.psi z (e c x))
    (hf : ∀ x ∈ φ c C, (D' c).phi q x = D.phi z (e c x)) :
    FANVM.Rl D (D' c) (φ c) (e c) A z q := by
  classical
  have f := D.lkF hz.1
  have M := mt_all (L.one c) (L.dul c) hz.1 hu hu'
  refine ⟨⟨_, hq⟩, fun x hx => ⟨hp x hx, ?_⟩⟩
  have he := (L.one c).mem A f.1 hu x hx
  rw [PM.im_eq hq, PM.im_eq hz, L.sum f.2 hu', D.gs f.1 _ he.1 u hu,
    ite_eq_right he.2, zero_mul, zero_add, Finset.sum_eq_single c]
  · exact Finset.sum_congr rfl fun y hy => by rw [hf y hy, M.g x hx y hy]
  · exact fun d _ hd => Finset.sum_eq_zero fun y hy => by
      rw [M.g0 x hx _ ((L.dul d).mem C f.2 hu' y hy).1
        (fun y' hy' h => L.dis C f.2 hu' c d hd.symm y' hy' y hy h), zero_mul]
  · exact fun h => absurd (Finset.mem_univ c) h
end Cones

/- Places for the two colour classes, with independently prescribed levels.
For a vertex in the fixed class the label is the original one. -/
section Lab
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem placeValid (n₀ n₁ : ℕ) (l : B) : IsPl χ (Xp χ st n₀ n₁ l) := by
  unfold Xp
  split_ifs with h
  · exact (up_it hM χ hst n₁ _).2.1 (by unfold IsPl; simp [h])
  · exact (up_it hM χ hst n₀ _).2.1 (by unfold IsPl; simp [h])

include hM hst in
theorem placeTime (n₀ n₁ : ℕ) (l : B) : (Xp χ st n₀ n₁ l).1 = if χ.colour l = true then 1 + (n₁ : ℤ) * χ.order else (n₀ : ℤ) * χ.order := by
  unfold Xp
  split_ifs with h
  · rw [(up_it hM χ hst n₁ _).1]
  · rw [(up_it hM χ hst n₀ _).1]; simp

include hM hst hm in
theorem placeWeight (n₀ n₁ : ℕ) (l : B) : lv χ (Xp χ st n₀ n₁ l) = sgv (if χ.colour l = true then n₁ else n₀ : ℕ) (TWM.fundW M l) := by
  unfold Xp
  split_ifs with h
  · rw [lv_it hM χ hst, lv1]
    congr 1
    ext j
    rw [F59.OppAux.prod_coeff]
    have h3 : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M l) = if j = l then 1 else 0 := by rw [← LINKM.ip_om hM χ l j, ip_gf]
    split_ifs with h4
    · rw [h3, if_neg (by rintro rfl; rw [h] at h4; exact Bool.noConfusion h4), sub_zero]
    · rw [sub_zero]
  · rw [lv_it hM χ hst, lv0]

include hM hst in
theorem placeInjective (n₀ n₁ : ℕ) : Function.Injective (Xp χ st n₀ n₁) := by
  have hi : Function.Injective (up χ st) := Function.LeftInverse.injective (dn_up hM χ hst)
  intro l k h
  have hh := PERC.two_h hM χ
  have t := congrArg Prod.fst h
  rw [placeTime hM χ hst, placeTime hM χ hst] at t
  have hc : χ.colour l = χ.colour k := by
    cases h1 : χ.colour l <;> cases h2 : χ.colour k <;> simp only [h1, h2, if_true, if_false, Bool.false_eq_true] at t ⊢
    · exfalso
      have h5 : (χ.order : ℤ) ∣ 1 := ⟨(n₀ : ℤ) - n₁, by linear_combination -t⟩
      have := Int.le_of_dvd one_pos h5; omega
    · exfalso
      have h5 : (χ.order : ℤ) ∣ 1 := ⟨(n₀ : ℤ) - n₁, by linear_combination t⟩
      have := Int.le_of_dvd one_pos h5; omega
  unfold Xp at h
  rw [hc] at h
  split_ifs at h with h1
  · exact congrArg Prod.snd (hi.iterate _ h)
  · exact congrArg Prod.snd (hi.iterate _ h)

include hM hm hst in
theorem levelWindow {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : ∃ C, IsCl χ st m C ∧ ∀ x, x ∈ Wn χ m C 0 ↔ ∃ l, x = Xp χ st n₀ n₁ l := by
  classical
  have hh := PERC.two_h hM χ

  have hC0 : ∀ k ≤ m, ∃ C, IsCl χ st m C ∧ (∀ l, χ.colour l = false → (0, l) ∈ C) ∧ ∀ l, χ.colour l = true → (up χ st)^[k] (1, l) ∈ C := fun k hk => by
    refine ⟨_, TUBE.pos_cl hM χ hm hst (Nat.sub_le m k), fun l hl => ⟨(0, l), by unfold IsPl; simp [hl], Or.inl rfl, SL_refl χ _⟩, fun l hl => ?_⟩
    have hp : IsPl χ (-1, l) := by unfold IsPl; simp [hl]
    obtain ⟨d1, d2, -⟩ := TUBE.dn_it hM χ hst (m - k) (-1, l)
    refine ⟨(dn χ st)^[m - k] (-1, l), d2 hp, Or.inr (by rw [d1]), 1, ?_⟩
    have e : ∀ n x, shk χ st m 1 ((dn χ st)^[n] x) = (dn χ st)^[n] (shk χ st m 1 x) := fun n => by
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply', VIII11M.sh_dn hM χ hst, ih, Function.iterate_succ_apply']
    have c : ∀ n x, (dn χ st)^[n] ((up χ st)^[n] x) = x := fun n => (Function.LeftInverse.iterate (dn_up hM χ hst) n)
    rw [e, sh_m1 hM χ hm hst hl]
    have : (up χ st)^[m] (1, l) = (up χ st)^[m - k] ((up χ st)^[k] (1, l)) := by rw [← Function.iterate_add_apply]; congr 2; omega
    rw [this, c]
  have hC : ∀ n, ∀ k ≤ m, ∃ C, IsCl χ st m C ∧ ∀ l, Xp χ st n (n + k) l ∈ C := fun n k hk => by
    induction n with
    | zero =>
      obtain ⟨C, c1, c2, c3⟩ := hC0 k hk
      refine ⟨C, c1, fun l => ?_⟩
      unfold Xp; split_ifs with h
      · rw [zero_add]; exact c3 l h
      · exact c2 l (by simpa using h)
    | succ n ih =>
      obtain ⟨C, c1, c2⟩ := ih
      refine ⟨_, cl_up hM χ hst c1, fun l => ⟨_, c2 l, ?_⟩⟩
      unfold Xp; split_ifs with h
      · rw [show n + 1 + k = (n + k) + 1 by ring]; exact (Function.iterate_succ_apply' (up χ st) (n + k) (1, l)).symm
      · exact (Function.iterate_succ_apply' (up χ st) n (0, l)).symm
  obtain ⟨C, c1, c2⟩ := hC n₀ (n₁ - n₀) (by omega)
  rw [show n₀ + (n₁ - n₀) = n₁ by omega] at c2
  have e : Finset.univ.image (Xp χ st n₀ n₁) = Wn χ m C 0 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      refine (mem_Wn χ).2 ⟨c2 l, ?_⟩
      have a0 : (0 : ℤ) ≤ n₀ * χ.order := by positivity
      have a1 : (n₀ : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast h0.trans h1) (by positivity)
      have a2 : (0 : ℤ) ≤ n₁ * χ.order := by positivity
      have a3 : (n₁ : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
      rw [placeTime hM χ hst]; unfold Lp
      split_ifs <;> constructor <;> linarith
    · rw [Finset.card_image_of_injective _ (placeInjective hM χ hst n₀ n₁)]
      exact card_le hM χ (Wn_Cmp hM χ c1.1 0)
  exact ⟨C, c1, fun x => by rw [← e]; simp [eq_comm]⟩

include hM hm hst in
theorem levelFacet {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : {v | ∃ l, v = Vp χ st m n₀ n₁ l} ∈ Fcs χ st m := by
  obtain ⟨C, c1, c2⟩ := levelWindow hM χ hm hst h0 h1
  refine ⟨C, 1, c1, ?_⟩
  ext v; unfold fac
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨_, (c2 _).2 ⟨l, rfl⟩, by rw [map_one]; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := (c2 a).1 ha
    exact ⟨l, by rw [map_one]; rfl⟩

theorem levelRay (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (n₀ n₁ : ℕ) (b : Bool) (l : B) :
    rv χ m b (Vp χ st m n₀ n₁ l) = ROTCM.phv (m * χ.order) ((if χ.colour l = true then (m : ℤ) - 2 * n₁ else -2 * n₀) + FUSSRAY.bt b) (TWM.fundW M l) := by
  unfold Vp
  rw [rv_cl, rr_phv, placeTime hM χ hst, placeWeight hM χ hm hst]
  split_ifs with h
  · rw [← phv_sg (m * χ.order) ((m : ℤ) - 2 * n₁ + FUSSRAY.bt b) n₁]
    congr 1; push_cast; ring
  · rw [← phv_sg (m * χ.order) (-2 * (n₀ : ℤ) + FUSSRAY.bt b) n₀]
    congr 1; push_cast; ring
end Lab

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)
variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hL in
theorem restrictPlace {n₀ n₁ : ℕ} (h0 : n₀ ≤ m) (h1 : n₁ ≤ m) (c : Fin r) (l : P c) : κ c (Xp (pchi χ (P c)) (s' c) n₀ n₁ l) = Xp χ st n₀ n₁ l.1 := by
  have e : (pchi χ (P c)).colour l = χ.colour l.1 := rfl
  unfold Xp; rw [e]
  cases h : χ.colour l.1
  · simpa using hL.b0 c l h n₀ h0
  · simpa using (hL.b1 c l h).2 n₁ h1

include hM hm2 hst hP hs hL in
theorem restrictVertex {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) (c : Fin r) (l : P c) : ph cs i κ τ 1 c (Vp (pchi χ (P c)) (s' c) m n₀ n₁ l) = Vp χ st m n₀ n₁ l.1 := by
  have hm : 1 ≤ m := by omega
  have hp := placeValid (hP.irr c) (pchi χ (P c)) (hs c) n₀ n₁ l
  obtain ⟨C, -, hC⟩ := levelWindow (hP.irr c) (pchi χ (P c)) hm (hs c) h0 h1
  obtain ⟨-, w1, w2⟩ := (mem_Wn _).1 ((hC _).2 ⟨l, rfl⟩)
  unfold Vp
  rw [LINKM.ph_cl χ hL 1 c hp, restrictPlace χ hL (h0.trans h1) h1]
  congr 1
  unfold LINKM.pv
  rw [← (hL.lv c _ hp w1 (by linarith)).2.2, restrictPlace χ hL (h0.trans h1) h1, map_one]; rfl

include hM hm2 hst in
theorem fixedVertex {n₀ n₁ : ℕ} (h : if χ.colour i = true then n₁ = m else n₀ = 0) : LINKM.vt χ st m i (1 : W) = Vp χ st m n₀ n₁ i := by
  have hm : 1 ≤ m := by omega
  have e := placeWeight hM χ hm hst n₀ n₁ i
  unfold LINKM.vt Vp LINKM.va
  rw [e, map_one]
  unfold Xp
  split_ifs at h ⊢ with hc
  · subst h
    rw [← sh_m1 hM χ hm hst hc]
    ext q
    have k1 : ∀ k : ℤ, shk χ st n₁ (k + 1) (-1, i) = shk χ st n₁ k (shk χ st n₁ 1 (-1, i)) := fun k => by rw [sh_sh' hM χ hst]
    have k2 : ∀ k : ℤ, sgv ((n₁ : ℤ) * (k + 1)) (TWM.fundW M i) = sgv ((n₁ : ℤ) * k) (sgv (n₁ : ℕ) (TWM.fundW M i)) := fun k => by
      rw [mul_add, mul_one, sgv_sg, sgv_sg, sgv_sg, smul_smul, sg_add]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k - 1, ?_⟩
      have a := k1 (k - 1); have b := k2 (k - 1)
      rw [sub_add_cancel] at a b
      exact Prod.ext a b
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, Prod.ext (k1 k).symm (k2 k).symm⟩
  · subst h; simp [sgv]

theorem finiteLevel (n₀ n₁ : ℕ) (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : ∃ A ∈ (PP).F, ∀ v, v ∈ A ↔ ∃ l, v = Vp χ st m n₀ n₁ l := by
  obtain ⟨A, hA⟩ := fin_of hM χ hst (levelFacet hM χ (by omega) hst h0 h1) (by omega)
  refine ⟨A, (mem_Fs hM χ (by omega) hst).2 (hA ▸ levelFacet hM χ (by omega) hst h0 h1), fun v => ?_⟩
  rw [← Finset.mem_coe, hA]; rfl

include hM hm2 hst in
theorem levelInjective (n₀ n₁ : ℕ) (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) : Function.Injective (Vp χ st m n₀ n₁) := by
  classical
  obtain ⟨A, hA, h⟩ := finiteLevel hM χ hm2 hst n₀ n₁ h0 h1
  have e : A = Finset.univ.image (Vp χ st m n₀ n₁) := by ext v; rw [h]; simp [eq_comm]
  have c : A.card = Fintype.card B := (PP).cd hA
  rw [e] at c
  exact fun x y hxy => Finset.card_image_iff.1 (c.trans Finset.card_univ.symm) (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) hxy

include hM hm2 hst hP hs hL in
theorem baseVertex (c : Fin r) (l : P c) :
    ph cs i κ τ 1 c (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m l) =
      vO cs χ st m l.1 := by
  have e : vO cs χ st m l.1 = Vp χ st m 0 m l.1 :=
    fixedVertex hM χ hm2 hst (by split_ifs <;> rfl)
  have e' : vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m l =
      Vp (pchi χ (P c)) (s' c) m 0 m l :=
    fixedVertex (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by split_ifs <;> rfl)
  rw [e, e']
  exact restrictVertex hM χ hm2 hst hP hs hL (Nat.zero_le m) le_rfl c l

theorem levelList (n₀ n₁ : ℕ) (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m) :
    ∃ A ∈ (PP).F, STARM.Lst A (Vp χ st m n₀ n₁) := by
  obtain ⟨A, hA, h⟩ := finiteLevel hM χ hm2 hst n₀ n₁ h0 h1
  refine ⟨A, hA, levelInjective hM χ hm2 hst n₀ n₁ h0 h1, fun x => ?_⟩
  rw [h]
  exact exists_congr fun _ => eq_comm

local notation "lkk" => lnk χ hm2 hP hs i κ τ 1
local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1

include hL hF hW in
theorem restrictedList {n₀ n₁ : ℕ} (h0 : n₀ ≤ n₁) (h1 : n₁ ≤ m)
    {A : Finset Cl} (hA : A ∈ (PP).F) (hu : LINKM.vt χ st m i 1 ∈ A)
    (ha : STARM.Lst A (Vp χ st m n₀ n₁)) (c : Fin r) :
    STARM.Lst (lkk c A) (Vp (pchi χ (P c)) (s' c) m n₀ n₁) := by
  obtain ⟨C, hC, hc⟩ := levelList (hP.irr c) (pchi χ (P c)) hm2 (hs c) n₀ n₁ h0 h1
  have e : C = lkk c A := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨l, rfl⟩ := (hc.2 x).1 hx
      unfold lnk
      refine Finset.mem_filter.2 ⟨PM.sub_V hC hx, ?_⟩
      rw [restrictVertex hM χ hm2 hst hP hs hL h0 h1]
      exact ha.mem l.1
    · rw [(QQ c).cd hC, (QQ c).cd
        (((lnkF_ok hM χ hm2 hst hP hs hF hW 1).one c).fac A hA hu)]
  rw [← e]
  exact hc

/- In each chord one colour is fixed. For the other colour the second
list either agrees or advances by one application of up. -/
theorem chordLink {n₀ n₁ k₀ k₁ : ℕ} {A C : Finset Cl}
    (hA : A ∈ (PP).F) (hC : C ∈ (PP).F)
    (ha : STARM.Lst A (Vp χ st m n₀ n₁)) (hc : STARM.Lst C (Vp χ st m k₀ k₁))
    (hsame : (n₀ = k₀ ∧ (k₁ = n₁ ∨ k₁ = n₁ + 1)) ∨
      (n₁ = k₁ ∧ (k₀ = n₀ ∨ k₀ = n₀ + 1))) :
    (PP).lk A C := by
  have aa : LK χ st m A A := (PP).self hA
  have cc : LK χ st m C C := (PP).self hC
  refine ⟨aa.1, cc.1, fun v hv w hw => ?_⟩
  obtain ⟨l, rfl⟩ := (ha.2 v).1 hv
  obtain ⟨j, rfl⟩ := (hc.2 w).1 hw
  by_cases h : Vp χ st m n₀ n₁ l = Vp χ st m k₀ k₁ l
  · rw [h]
    exact cc.2.2 _ (hc.mem l) _ (hc.mem j)
  by_cases h' : Vp χ st m n₀ n₁ j = Vp χ st m k₀ k₁ j
  · rw [← h']
    exact aa.2.2 _ (ha.mem l) _ (ha.mem j)
  have step : (Xp χ st k₀ k₁ j).1 - (Xp χ st n₀ n₁ l).1 = χ.order := by
    rw [placeTime hM χ hst, placeTime hM χ hst]
    rcases hsame with (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact absurd rfl h
    · have h₁ : χ.colour l = true := by
        by_contra hn
        exact h (by simp only [Vp, Xp, hn, Bool.false_eq_true, ite_false])
      have h₂ : χ.colour j = true := by
        by_contra hn
        exact h' (by simp only [Vp, Xp, hn, Bool.false_eq_true, ite_false])
      rw [ite_eq_left h₂, ite_eq_left h₁]
      push_cast
      ring
    · exact absurd rfl h
    · have h₁ : χ.colour l ≠ true := fun e => h (by simp only [Vp, Xp, e, ite_true])
      have h₂ : χ.colour j ≠ true := fun e => h' (by simp only [Vp, Xp, e, ite_true])
      rw [ite_eq_right h₂, ite_eq_right h₁]
      push_cast
      ring
  have hlen := VIII11M.two_h hM χ hm2
  refine ⟨_, _, (1 : W), placeValid hM χ hst n₀ n₁ l, placeValid hM χ hst k₀ k₁ j,
    by rw [step]; positivity, by omega, ?_, ?_, Or.inl step.le⟩
  · rw [map_one] <;> rfl
  · rw [map_one] <;> rfl

/- Interpolating the two lists of ray coefficients commutes with projection.
This formulation allows arbitrary nonnegative coefficients. In particular
it applies with the two weights 1 - t and t on the moving colour. -/
include hL hF hW in
theorem chordProjection {n₀ n₁ k₀ k₁ : ℕ}
    (ha0 : n₀ ≤ n₁) (ha1 : n₁ ≤ m) (hb0 : k₀ ≤ k₁) (hb1 : k₁ ≤ m)
    (hfix : if χ.colour i = true then n₁ = m ∧ k₁ = m else n₀ = 0 ∧ k₀ = 0)
    (hsame : (n₀ = k₀ ∧ (k₁ = n₁ ∨ k₁ = n₁ + 1)) ∨
      (n₁ = k₁ ∧ (k₀ = n₀ ∨ k₀ = n₀ + 1)))
    (a b : B → ℝ) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (hi : 0 < a i) :
    let z := ∑ l, a l • rv χ m false (Vp χ st m n₀ n₁ l) +
             ∑ l, b l • rv χ m true (Vp χ st m k₀ k₁ l)
    0 < psiV χ st m z (LINKM.vt χ st m i 1) ∧ ∀ c, pzz c z =
        ∑ l : P c, a l.1 • rv (pchi χ (P c)) m false (Vp (pchi χ (P c)) (s' c) m n₀ n₁ l) +
        ∑ l : P c, b l.1 • rv (pchi χ (P c)) m true (Vp (pchi χ (P c)) (s' c) m k₀ k₁ l) := by
  classical
  obtain ⟨A, hA, la⟩ := levelList hM χ hm2 hst _ _ ha0 ha1
  obtain ⟨C, hC, lc⟩ := levelList hM χ hm2 hst _ _ hb0 hb1
  have link := chordLink hM χ hm2 hst hA hC la lc hsame
  have ea : LINKM.vt χ st m i 1 = Vp χ st m n₀ n₁ i :=
    fixedVertex hM χ hm2 hst (by split_ifs at hfix ⊢ <;> exact hfix.1)
  have ec : LINKM.vt χ st m i 1 = Vp χ st m k₀ k₁ i :=
    fixedVertex hM χ hm2 hst (by split_ifs at hfix ⊢ <;> exact hfix.2)
  have hu : LINKM.vt χ st m i 1 ∈ A := by rw [ea]; exact la.mem i
  have hv : LINKM.vt χ st m i 1 ∈ C := by rw [ec]; exact lc.mem i
  obtain ⟨hz, hp, hf⟩ := coneCoordinates (D := PP) link la lc a b ha hb
  have hpos := hi.trans_eq (hp i).symm
  rw [← ea] at hpos
  refine ⟨hpos, fun c => ?_⟩
  have L := lnkF_ok hM χ hm2 hst hP hs hF hW 1
  have la' := restrictedList hM χ hm2 hst hP hs hL hF hW ha0 ha1 hA hu la c
  have lc' := restrictedList hM χ hm2 hst hP hs hL hF hW hb0 hb1 hC hv lc c
  obtain ⟨hq, hp', hf'⟩ := coneCoordinates (D := QQ c) (mt_all (L.one c) (L.dul c) link hu hv).lk
    la' lc' (fun l => a l.1) (fun l => b l.1) (fun l => ha _) (fun l => hb _)
  refine (((ptm hM χ hm2 hst hP hs hF hW 1).rl c _ hpos A C hz).2.2 _
    (restrictCone L hz hu hv c hq ?_ ?_)).symm
  · intro x hx
    obtain ⟨l, rfl⟩ := (la'.2 x).1 hx
    rw [restrictVertex hM χ hm2 hst hP hs hL ha0 ha1]
    exact (hp' l).trans (hp l.1).symm
  · intro x hx
    obtain ⟨l, rfl⟩ := (lc'.2 x).1 hx
    rw [restrictVertex hM χ hm2 hst hP hs hL hb0 hb1]
    exact (hf' l).trans (hf l.1).symm

end Main

section Chamber
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
theorem phaseAdd (H : ℕ) (n : ℤ) (y y' : B →₀ ℝ) : ROTCM.phv H n (y + y') = ROTCM.phv H n y + ROTCM.phv H n y' := by
  unfold ROTCM.phv; simp [smul_add]
theorem phaseSmul (H : ℕ) (n : ℤ) (c : ℝ) (y : B →₀ ℝ) : ROTCM.phv H n (c • y) = c • ROTCM.phv H n y := by
  unfold ROTCM.phv; exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)
theorem phaseSum {ι : Type} (s : Finset ι) (H : ℕ) (n : ℤ) (f : ι → B →₀ ℝ) : ROTCM.phv H n (∑ j ∈ s, f j) = ∑ j ∈ s, ROTCM.phv H n (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold ROTCM.phv; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, phaseAdd, ih]

theorem realPhase (χ : Bicolouring cs) (m : ℕ) (x : B → ℝ) : chP M x = ROTCM.phv (m * χ.order) 0 (∑ l, x l • TWM.fundW M l) := by
  unfold chP ROTCM.phv; simp

theorem rotatedPhase (χ : Bicolouring cs) (m : ℕ) (x : B → ℝ) : chZ χ m x = ROTCM.phv (m * χ.order) (-m) (∑ l, x l • TWM.fundW M l) := by
  unfold chZ chP ROTCM.phv
  rw [ROTCM.rotL_apply]
  have e : -(Real.pi * m / ((m : ℝ) * χ.order + 2)) = Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / (((m * χ.order : ℕ) : ℝ) + 2) := by push_cast; ring
  rw [e]; simp
theorem chosenPhase {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) :
    chS χ m σ x = ROTCM.phv (m * χ.order) (if σ = true then -(m : ℤ) else 0) (∑ l, x l • TWM.fundW M l) := by
  unfold chS; split_ifs
  · exact rotatedPhase χ m x
  · exact realPhase χ m x

theorem chosenCoordinate {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) (l : B) :
    QC χ m σ (chS χ m σ x) l = QCc χ m σ l * x l := by
  have h : ip M (simpleRoot l) (∑ k, x k • TWM.fundW M k) = x l := by
    rw [map_sum, Finset.sum_eq_single l (fun k _ hk => by rw [map_smul, LINKM.ip_om hM χ k l, ite_eq_right hk.symm, smul_zero]) fun h => absurd (Finset.mem_univ l) h, map_smul, LINKM.ip_om hM χ l l, ite_eq_left rfl]
    simp
  unfold QC chS
  cases σ
  · simp only [Bool.false_eq_true, ite_false]; unfold chP; rw [h]
  · simp only [ite_true]
    unfold chZ
    rw [show ROTCM.rotL B (Real.pi * m / ((m : ℝ) * χ.order + 2)) (ROTCM.rotL B (-(Real.pi * m / ((m : ℝ) * χ.order + 2))) (chP M x)) = chP M x by
      rw [ROTCM.rotL_apply, ROTCM.rotL_apply]; unfold chP
      simp only [smul_zero, sub_zero, add_zero, Real.cos_neg, Real.sin_neg, smul_smul, ← sub_smul, ← add_smul]
      refine Prod.ext ?_ ?_
      · show (_ : ℝ) • _ = _
        rw [show ∀ a b : ℝ, a * a - b * -b = a ^ 2 + b ^ 2 from fun a b => by ring, Real.cos_sq_add_sin_sq, one_smul]
      · show (_ : ℝ) • _ = _
        rw [show ∀ a b : ℝ, b * a + a * -b = 0 from fun a b => by ring, zero_smul]]
    unfold chP; rw [h]

/- A point of the j-th chord. The parameter t is the fraction on the
second ray. It runs backwards on steps starting on that ray. For the
negative turn the even and odd phases are -2n and -2k+1. For the
positive turn they are m-2n and m-2k+1. -/
noncomputable def chord (χ : Bicolouring cs) (st : B → B) (m : ℕ)
    (σ : Bool) (x : B → ℝ) (j : ℕ) (t : ℝ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ∑ l, (if χ.colour l = σ then x l else (1 - t) * x l) •
    rv χ m false (Vp χ st m (if σ = true then (j + 1) / 2 else 0)
      (if σ = true then m else m - (j + 1) / 2) l) +
  ∑ l, (if χ.colour l = σ then 0 else t * x l) •
    rv χ m true (Vp χ st m (if σ = true then j / 2 + 1 else 0)
      (if σ = true then m else m - j / 2) l)

/- At the end the moving rays have reached the common phase. -/
theorem chordEnd (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
    {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (σ : Bool) (x : B → ℝ) :
    chS χ m σ x = chord χ st m σ x (m - 1) (if m % 2 = 1 then 1 else 0) := by
  unfold chord
  rw [chosenPhase, phaseSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [phaseSmul, levelRay χ hM hm hst, levelRay χ hM hm hst]
  have b0 : FUSSRAY.bt false = 0 := rfl
  have b1 : FUSSRAY.bt true = 1 := rfl
  rw [b0, b1]
  by_cases ho : m % 2 = 1 <;> cases σ <;> cases hc : χ.colour l <;>
    simp only [ho, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      sub_self, sub_zero, zero_mul, one_mul, zero_smul, add_zero, zero_add]
  all_goals congr 2 <;> omega

end Chamber

section Path
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1

include hL hF hW in
theorem projectChords (x : B → ℝ) (hx : ∀ l, 0 < x l) (j : ℕ) (hj : j < m)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < psiV χ st m (chord χ st m (χ.colour i) x j t) (vO cs χ st m i) ∧
    ∀ c, pzz c (chord χ st m (χ.colour i) x j t) =
      chord (pchi χ (P c)) (s' c) m (χ.colour i) (fun l => x l.1) j t := by
  let σ := χ.colour i
  let a : B → ℝ := fun l => if χ.colour l = σ then x l else (1 - t) * x l
  let b : B → ℝ := fun l => if χ.colour l = σ then 0 else t * x l
  have ha : ∀ l, 0 ≤ a l := fun l => by
    unfold a
    split_ifs
    · exact (hx l).le
    · exact mul_nonneg (sub_nonneg.2 ht.2) (hx l).le
  have hb : ∀ l, 0 ≤ b l := fun l => by
    unfold b
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ht.1 (hx l).le
  have hi : 0 < a i := by simpa [a, σ] using hx i
  refine chordProjection hM χ hm2 hst hP hs hL hF hW
    (n₀ := if χ.colour i = true then (j + 1) / 2 else 0)
    (n₁ := if χ.colour i = true then m else m - (j + 1) / 2)
    (k₀ := if χ.colour i = true then j / 2 + 1 else 0)
    (k₁ := if χ.colour i = true then m else m - j / 2)
    ?_ ?_ ?_ ?_ ?_ ?_ a b ha hb hi
  all_goals split_ifs <;> omega

include hL hF hW in
theorem chamber (x : B → ℝ) (hx : ∀ l, 0 < x l) :
    0 < psiV χ st m (chS χ m (χ.colour i) x) (vO cs χ st m i) ∧
    (∀ c, pzz c (chS χ m (χ.colour i) x) =
      chS (pchi χ (P c)) m (χ.colour i) fun l => x l.1) ∧
    ∀ c (l : P c), QC χ m (χ.colour i) (chS χ m (χ.colour i) x) l.1 =
      QC (pchi χ (P c)) m (χ.colour i) (pzz c (chS χ m (χ.colour i) x)) l := by
  have hm : 1 ≤ m := by omega
  have h := projectChords hM χ hm2 hst hP hs hL hF hW x hx (m - 1) (by omega)
    (if m % 2 = 1 then 1 else 0) (by split_ifs <;> simp)
  rw [← chordEnd hM χ hm hst] at h
  have e : ∀ c, pzz c (chS χ m (χ.colour i) x) =
      chS (pchi χ (P c)) m (χ.colour i) fun l => x l.1 := fun c => by
    rw [h.2 c, chordEnd (hP.irr c) (pchi χ (P c)) hm (hs c)]
  refine ⟨h.1, e, fun c l => ?_⟩
  rw [e, chosenCoordinate hM, chosenCoordinate (hP.irr c)]
  rfl

end Path

/- Quotient descent and the straight homotopy are independent of the fan. -/
section Hty

theorem descendRetraction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (rX : X → X → Prop) (rY : Y → Y → Prop) (p : X → Y) (hp : Continuous p) (s : Y → X) (hs : Continuous s) (ps : ∀ y, p (s y) = y)
    (H : unitInterval × X → X) (hH : Continuous H) (H0 : ∀ x, H (0, x) = s (p x)) (H1 : ∀ x, H (1, x) = x) (kp : ∀ x x', rX x x' → rY (p x) (p x')) (ks : ∀ y y', rY y y' → rX (s y) (s y'))
    (kH : ∀ t x x', rX x x' → rX (H (t, x)) (H (t, x'))) : ∃ e : ContinuousMap.HomotopyEquiv (Quot rX) (Quot rY), ∀ x, e (Quot.mk rX x) = Quot.mk rY (p x) := by
  let f : C(Quot rX, Quot rY) := ⟨Quot.map p kp, continuous_quot_lift _ (continuous_quot_mk.comp hp)⟩
  let g : C(Quot rY, Quot rX) := ⟨Quot.map s ks, continuous_quot_lift _ (continuous_quot_mk.comp hs)⟩
  let G : unitInterval × Quot rX → Quot rX := fun q => Quot.map (fun x => H (q.1, x)) (kH q.1) q.2
  have hG : Continuous G := (isQuotientMap_quot_mk (r := rX)).continuous_lift_prod_right (g := G) (continuous_quot_mk.comp hH)
  refine ⟨⟨f, g, ⟨⟨⟨G, hG⟩, ?_, ?_⟩⟩, ?_⟩, fun x => rfl⟩
  · rintro ⟨x⟩; exact congrArg (Quot.mk rX) (H0 x)
  · rintro ⟨x⟩; exact congrArg (Quot.mk rX) (H1 x)
  · have : f.comp g = ContinuousMap.id _ := by ext ⟨y⟩; exact congrArg (Quot.mk rY) (ps y)
    rw [this]

private noncomputable def height (t : unitInterval) (q : ℂ) : ℂ :=
  ((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * q

private theorem height_pos (t : unitInterval) {q : ℂ} (hq : 0 < q.re) :
    0 < (height t q).re := by
  simp only [height, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases eq_or_lt_of_le t.2.1 with h | h
  · rw [← h]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos h hq)

/- A chart coordinate that differs from the global one by an imaginary
translation still parametrizes the whole fibre bijectively. -/
theorem translatedFibre {X Y : Type} (S : X → Prop) (p : X → Y)
    (y Q : X → ℂ) (s : Y × ℂ → X) (b : Y) (a : ℝ)
    (hs : ∀ q : ℂ, 0 < q.re → S (s (b, q)) ∧ p (s (b, q)) = b ∧ y (s (b, q)) = q)
    (hy : ∀ x, S x → s (p x, y x) = x)
    (hQ : ∀ x, S x ∧ p x = b → Q x = y x + Complex.I * a)
    (q : ℂ) (hq : 0 < q.re) :
    ∃! x, (S x ∧ p x = b) ∧ Q x = q := by
  let z := q - Complex.I * (a : ℂ)
  have hz : 0 < z.re := by simpa [z] using hq
  obtain ⟨h₁, h₂, h₃⟩ := hs z hz
  refine ⟨s (b, z), ⟨⟨h₁, h₂⟩, ?_⟩, fun x hx => ?_⟩
  · rw [hQ _ ⟨h₁, h₂⟩, h₃]
    exact sub_add_cancel _ _
  · have e : y x = z := by unfold z; rw [← hx.2, hQ x hx.1, add_sub_cancel_right]
    have h := hy x hx.1.1
    rw [hx.1.2, e] at h
    exact h.symm
end Hty

section Fin
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
include hF hW in
theorem mirrorCriterion {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i 1)) :
    OnMir cs z ↔ ∃ c, OnMir (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c z) := by
  have h := FANVM.reg_fan hM χ hm2 hst hP hs hF hW 1 (e := toVC cs z) (by rw [LinearEquiv.symm_apply_apply]; exact hz)
  rw [LinearEquiv.symm_apply_apply, ← ENDN.reg_mir, LinearEquiv.symm_apply_apply] at h
  rw [← not_iff_not, h, not_exists]
  exact forall_congr' fun c => by rw [← ENDN.reg_mir, LinearEquiv.symm_apply_apply]

/- The section is the inverse chart at height one. Equivariance of the
height means that taking the mean over the stabilizer fixes the section. -/
include hF hW in
theorem contractFibres : ∃ (hp : ∀ z : StO cs χ st m (LINKM.vt χ st m i 1), ∀ c, ¬ OnMir (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c z.1)) (e : ContinuousMap.HomotopyEquiv (Quot (rSt cs χ st m (LINKM.vt χ st m i 1) i)) (Quot (rMp cs P))),
    ∀ z, e (Quot.mk _ z) = Quot.mk _ ⟨fun c => pz hM χ hm2 hst hP hs hF hW 1 c z.1, hp z⟩ := by
  have hp : ∀ z : StO cs χ st m (LINKM.vt χ st m i 1), ∀ c, ¬ OnMir (pcs cs (P c)) (pz hM χ hm2 hst hP hs hF hW 1 c z.1) := fun z c h => z.2.2 ((mirrorCriterion hM χ hm2 hst hP hs hF hW z.2.1).2 ⟨c, h⟩)
  refine ⟨hp, ?_⟩
  obtain ⟨y, s, y1, y2, -, s1, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1

  have act : ∀ w ∈ F16.parabolic cs {j | j ≠ i}, ∀ u, Pts cs w u → ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i 1) → 0 < psiV χ st m (FUSSRAY.wL cs w z) (LINKM.vt χ st m i 1) ∧
      (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c (FUSSRAY.wL cs w z) = FUSSRAY.wL (pcs cs (P c)) (u c) (pz hM χ hm2 hst hP hs hF hW 1 c z)) ∧ y (FUSSRAY.wL cs w z) = y z := fun w hw u hu z hz => by
    have fw := (LINKM.fix_om hM χ i w).2 hw
    have e : (1 : W) * w * 1⁻¹ = w := by group
    have a := pz_n hM χ hm2 hst hP hs hF hW fw hu 1 hz
    have b := y_n hM χ hm2 hst hP hs hF hW fw hu 1 (y := y) (fun z hz => (y2 z hz).2) hz
    rw [e] at a b
    exact ⟨by rw [a.1]; exact hz, a.2, b⟩
  have sact : ∀ w ∈ F16.parabolic cs {j | j ≠ i}, ∀ u, Pts cs w u → ∀ q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ, 0 < q.2.re → s (fun c => FUSSRAY.wL (pcs cs (P c)) (u c) (q.1 c), q.2) = FUSSRAY.wL cs w (s q) := fun w hw u hu q hq => by
    obtain ⟨a1, a2, a3⟩ := s2 q hq
    obtain ⟨b1, b2, b3⟩ := act w hw u hu _ a1
    have := s3 _ b1
    rw [b3, a3] at this
    rw [← this]
    congr 2
    funext c; rw [b2, a2]
  have so : ∀ q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ, 0 < q.2.re → (∀ c, ¬ OnMir (pcs cs (P c)) (q.1 c)) → 0 < psiV χ st m (s q) (LINKM.vt χ st m i 1) ∧ ¬ OnMir cs (s q) := fun q hq h => by
    obtain ⟨a1, a2, -⟩ := s2 q hq
    refine ⟨a1, fun h1 => ?_⟩
    obtain ⟨c, hc⟩ := (mirrorCriterion hM χ hm2 hst hP hs hF hW a1).1 h1
    rw [a2] at hc; exact h c hc
  have hre (t : unitInterval) (z : StO cs χ st m (LINKM.vt χ st m i 1)) :
      0 < (height t (y z.1)).re :=
    height_pos t (by rw [(y2 z.1 z.2.1).1]; exact z.2.1)
  have pc : Continuous fun z : StO cs χ st m (LINKM.vt χ st m i 1) => fun c => pz hM χ hm2 hst hP hs hF hW 1 c z.1 :=
    continuous_pi fun c => (pz_cont hM χ hm2 hst hP hs hF hW 1 c).comp_continuous continuous_subtype_val fun z => z.2.1
  have yc : Continuous fun z : StO cs χ st m (LINKM.vt χ st m i 1) => y z.1 := y1.comp_continuous continuous_subtype_val fun z => z.2.1
  have ht : Continuous (fun q : unitInterval × StO cs χ st m (LINKM.vt χ st m i 1) =>
      height q.1 (y q.2.1)) := by
    unfold height
    exact (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (yc.comp continuous_snd))
  refine descendRetraction (rSt cs χ st m (LINKM.vt χ st m i 1) i) (rMp cs P)
    (fun z => ⟨fun c => pz hM χ hm2 hst hP hs hF hW 1 c z.1, hp z⟩) (pc.subtype_mk _)
    (fun q => ⟨s (q.1, 1), so _ (by simp) q.2⟩)
    ((s1.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun q => by simp).subtype_mk _)
    (fun q => Subtype.ext (funext fun c => (s2 (q.1, 1) (by simp)).2.1 c))
    (fun q => ⟨s (fun c => pz hM χ hm2 hst hP hs hF hW 1 c q.2.1, height q.1 (y q.2.1)),
      so _ (hre q.1 q.2) (hp q.2)⟩)
    (Continuous.subtype_mk
      (s1.comp_continuous ((pc.comp continuous_snd).prodMk ht) fun q => hre q.1 q.2) _)
    (fun z => ?_) (fun z => ?_) ?_ ?_ ?_
  · refine Subtype.ext ?_
    show s (_, height 0 _) = s (_, _)
    simp [height]
  · refine Subtype.ext ?_
    show s (_, height 1 _) = _
    rw [show ∀ a, height 1 a = a by intro a; simp [height]]
    exact s3 z.1 z.2.1
  · rintro z z' ⟨w, hw, h⟩
    obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
    exact ⟨u, fun c => by show pz hM χ hm2 hst hP hs hF hW 1 c z'.1 = _; rw [h]; exact (act w hw u hu z.1 z.2.1).2.1 c⟩
  · rintro q q' ⟨u, hu⟩
    obtain ⟨w, hw, h⟩ := LINKM.glue_ex' (cs := cs) hP u
    refine ⟨w, hw, ?_⟩
    show s (q'.1, 1) = _
    rw [← sact w hw u h (q.1, 1) (by simp)]
    congr 2; exact funext hu
  · rintro t z z' ⟨w, hw, h⟩
    obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
    refine ⟨w, hw, ?_⟩
    obtain ⟨b1, b2, b3⟩ := act w hw u hu z.1 z.2.1
    show s (_, _) = FUSSRAY.wL cs w (s (_, _))
    rw [← sact w hw u hu _ (hre t z), h, b3, funext b2]
end Fin

section Last
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
theorem projW_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
    (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) :
    ProjSt cs hM χ m hm2 st hst i r P hP s' hs (ph cs i κ τ 1) (fun c A => lnk χ hm2 hP hs i κ τ 1 c A) (fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z) := by
  classical
  have L := lnkF_ok hM χ hm2 hst hP hs hF hW 1
  have hpt := ptm hM χ hm2 hst hP hs hF hW 1
  obtain ⟨y, s, -, y2, -, -, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  have rl : ∀ {z : (B →₀ ℝ) × (B →₀ ℝ)}, 0 < psiV χ st m z (LINKM.vt χ st m i 1) → ∀ {A C}, (MP hM χ hm2 hst).At z A C → ∀ c p, (∃ B', (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).At p (lnk χ hm2 hP hs i κ τ 1 c A) B') →
      (∀ x ∈ lnk χ hm2 hP hs i κ τ 1 c A, (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).QA (lnk χ hm2 hP hs i κ τ 1 c A) p x = (MP hM χ hm2 hst).QA A z (ph cs i κ τ 1 c x)) → p = pz hM χ hm2 hst hP hs hF hW 1 c z := fun {z} hz {A C} hA c p h1 h2 => by
    refine ((hpt.rl c z hz A C hA).2.2 p ⟨h1, fun x hx => ?_⟩)
    have h3 := h2 x hx
    unfold PM.QA at h3
    exact ⟨by simpa using congrArg Complex.re h3, by simpa using congrArg Complex.im h3⟩
  have back : ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i 1) → ∀ A ∈ (MP hM χ hm2 hst).F, LINKM.vt χ st m i 1 ∈ A → (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c z ∈ (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).St (lnk χ hm2 hP hs i κ τ 1 c A)) → z ∈ (MP hM χ hm2 hst).St A :=
    fun z hz A hA hv h => at_of_lnk hM χ hm2 hst hP hs hF hW 1 hz hA hv h
  refine ⟨?_, ?_, ?_, continuousOn_pi.2 hpt.ct, ?_, back, ?_,
    fun z hz => mirrorCriterion hM χ hm2 hst hP hs hF hW hz,
    contractFibres hM χ hm2 hst hP hs hF hW,
    chamber hM χ hm2 hst hP hs hL hF hW⟩
  · intro A hA hv
    refine ⟨fun c => (L.one c).fac A hA hv, fun a => ⟨fun ha => ?_, ?_⟩⟩
    · by_cases h1 : a = LINKM.vt χ st m i 1
      · exact Or.inl h1
      · exact Or.inr (L.sur A hA hv a ha h1)
    · rintro (rfl | ⟨c, x, hx, rfl⟩)
      · exact hv
      · exact ((L.one c).mem A hA hv x hx).1
  · intro A' hA'
    have hA2 : ∀ c, (A' c : Set (Vx (P c))) ∈ Fcs (pchi χ (P c)) (s' c) m := fun c => (mem_Fs (hP.irr c) (pchi χ (P c)) (by omega) (hs c)).1 (hA' c)
    obtain ⟨k1, k2⟩ := (hF 1).1.mapsTo hA2
    obtain ⟨A, hA⟩ := fin_of hM χ hst k1 (by omega)
    have g1 : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (hA ▸ k1)
    have g2 : LINKM.vt χ st m i 1 ∈ A := by rw [← Finset.mem_coe, hA]; exact k2
    have g3 : ∀ c, lnk χ hm2 hP hs i κ τ 1 c A = A' c := fun c => Finset.coe_injective (lnk_star χ hm2 hP hs hF hA2 hA.symm c)
    exact ⟨A, ⟨g1, g2, g3⟩, fun A₂ h => L.ext h.1 h.2.1 g1 g2 fun c => (h.2.2 c).trans (g3 c).symm⟩
  · rintro z hz A ⟨C, hC⟩
    have k := fun c => pz_at hM χ hm2 hst hP hs hF hW 1 c hz hC
    have hv : LINKM.vt χ st m i 1 ∈ A := by by_contra hn; exact hz.ne' (hC.2.1 _ hn)
    exact ⟨hv, fun c => ⟨(k c).2.1, (k c).2.2, fun p h1 h2 => rl hz hC c p h1 h2⟩⟩
  · intro w hw
    refine ⟨LINKM.split_ex' (cs := cs) hP hw, fun u hu z hz => ?_⟩
    have e : (1 : W) * w * 1⁻¹ = w := by group
    have a := pz_n hM χ hm2 hst hP hs hF hW ((LINKM.fix_om hM χ i w).2 hw) hu 1 hz
    rw [e] at a
    exact ⟨hz.trans_eq a.1.symm, a.2⟩
  · intro A hA hv p hp
    have key : ∀ z, (0 < psiV χ st m z (LINKM.vt χ st m i 1) ∧ (fun c => pz hM χ hm2 hst hP hs hF hW 1 c z) = p) → ∃ C, (MP hM χ hm2 hst).At z A C := fun z hz => back z hz.1 A hA hv fun c => by rw [congrFun hz.2 c]; exact hp c
    have reQ : ∀ z, ((MP hM χ hm2 hst).QA A z (LINKM.vt χ st m i 1)).re = psiV χ st m z (LINKM.vt χ st m i 1) := fun z => by
      unfold PM.QA; simp; rfl
    refine ⟨fun z => ⟨fun hz => ?_, fun ⟨⟨C, hC⟩, h2, h3⟩ => ?_⟩, fun q hq => ?_⟩
    · obtain ⟨C, hC⟩ := key z hz
      exact ⟨⟨C, hC⟩, fun c x hx => by rw [← congrFun hz.2 c]; exact ((pz_at hM χ hm2 hst hP hs hF hW 1 c hz.1 hC).2.2 x hx).symm, by rw [reQ]; exact hz.1⟩
    · rw [reQ] at h3
      exact ⟨h3, funext fun c => (rl h3 hC c (p c) (hp c) fun x hx => (h2 c x hx).symm).symm⟩
    · refine translatedFibre
        (fun z => 0 < psiV χ st m z (LINKM.vt χ st m i 1))
        (fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z)
        y (fun z => (MP hM χ hm2 hst).QA A z (LINKM.vt χ st m i 1))
        s p (tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ))
          (MP hM χ hm2 hst) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c))
          (LINKM.vt χ st m i 1) (ph cs i κ τ 1) A p) ?_ s3 ?_ q hq
      · intro w hw
        obtain ⟨h₁, h₂, h₃⟩ := s2 (p, w) hw
        exact ⟨h₁, funext h₂, h₃⟩
      · intro z hz
        obtain ⟨C, hC⟩ := key z hz
        rw [(y2 z hz.1).2 A C hC, ← hz.2]
end Last

/- Flat germs. Reading a coefficient only needs a short positive
segment in the first ray. This applies even on the boundary of a cone. -/
section Flat
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
theorem flatLinearForm {χ : Bicolouring cs} {st : B → B} {m : ℕ} {z₀ z₁ : V × V} {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₀ c) (h1 : z₁ ∈ c.source) (L : B → ℝ) : Fl χ st m z₁ fun z => ∑ i, (L i : ℂ) * c z i := by
  obtain ⟨T, hT⟩ := hc.dn
  refine ⟨fun A a => ∑ i, L i * T A i a, ?_⟩
  filter_upwards [c.open_source.mem_nhds h1] with z hz A hA
  simp only [hT z hz A hA, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "Dfan" => MP hM χ hm2 hst

theorem raySlope {z : V × V} {g : V × V → ℂ} {T : Finset Cl → Cl → ℝ}
    (hg : PLZ5.Rep χ st m z g T) {A : Finset Cl} (hA : z ∈ Stc χ st m A)
    {v : Cl} (hv : v ∈ A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧
      g (z + t • (Dfan).r1 v) - g z = (T A v : ℂ) * t := by
  have ht : Tendsto (fun t : ℝ => z + t • (Dfan).r1 v) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + t • (Dfan).r1 v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have hA' := hA
  rw [Stc_eq hM χ hm2 hst] at hA'
  obtain ⟨C, hat⟩ := hA'
  unfold PLZ5.Rep at hg
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually hg),
    self_mem_nhdsWithin] with t h ht'
  have ht0 : 0 < t := ht'
  obtain ⟨hz', hp, hi⟩ := FANVM.ray1 hat hv ht0.le
  have hA₁ : z + t • (Dfan).r1 v ∈ Stc χ st m A := by
    rw [Stc_eq hM χ hm2 hst]
    exact ⟨C, hz'⟩
  refine ⟨ht0, ?_⟩
  rw [h A hA₁, hg.self_of_nhds A hA, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single v]
  · rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst]
    unfold PM.QA
    rw [hp, hi, ite_eq_left rfl, Complex.ofReal_add]
    ring
  · intro w _ hw
    rw [QU_eq hM χ hm2 hst, QU_eq hM χ hm2 hst]
    unfold PM.QA
    rw [hp, hi, ite_eq_right hw, add_zero, sub_self]
  · exact fun h => absurd hv h

include hM hst hm2 in
theorem sameSlope {z : V × V} {g g' : V × V → ℂ} {T T' : Finset Cl → Cl → ℝ}
    (e : g =ᶠ[𝓝 z] g') (h : PLZ5.Rep χ st m z g T) (h' : PLZ5.Rep χ st m z g' T')
    {A A' : Finset Cl} (hA : z ∈ Stc χ st m A) (hA' : z ∈ Stc χ st m A')
    {v : Cl} (ha : v ∈ A) (ha' : v ∈ A') : T A v = T' A' v := by
  have h'' : PLZ5.Rep χ st m z g T' := by
    unfold PLZ5.Rep at h' ⊢
    filter_upwards [e, h'] with w hw hw'
    rw [hw]
    exact hw'
  obtain ⟨t, ⟨ht, h₁⟩, _, h₂⟩ :=
    ((raySlope hM χ hm2 hst h hA ha).and (raySlope hM χ hm2 hst h'' hA' ha')).exists
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact_mod_cast mul_right_cancel₀ hn (h₁.symm.trans h₂)

/- A full flat germ is determined by its formula on one incident star. -/
include hM hst hm2 in
theorem oneStar {z₀ : V × V} (hz : ¬ OnMir cs z₀) {As : Finset Cl}
    (hAs : z₀ ∈ Stc χ st m As) {g g' : V × V → ℂ}
    (hg : Fl χ st m z₀ g) (hg' : Fl χ st m z₀ g')
    (k0 : ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m As → g z = g' z) :
    g =ᶠ[𝓝 z₀] g' := by
  obtain ⟨T, h⟩ := hg
  obtain ⟨T2, h2⟩ := hg'
  obtain ⟨T4, hT, e, e0, e1, e2, e3, -, -, e4⟩ := (flat4 hM χ hm2 hst hz).2 As hAs
  have k := e4 (fun z a' => e z a' + (g z - g' z)) (by
    filter_upwards [k0, e.open_source.mem_nhds e0] with z a b hA a'
    rw [a hA, sub_self, add_zero]; exact e2 z b hA a') (fun A hA => ⟨fun a' a => T4 A a' a + T A a - T2 A a, by
    filter_upwards [h, h2, e.open_source.mem_nhds e0] with z a b b' hz1 a'
    rw [e3 A hA z b' hz1 a', a A hz1, b A hz1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring⟩)
  have hne : As.Nonempty := by
    haveI : Nonempty B := hM.1
    have : As.card = Fintype.card B := (MP hM χ hm2 hst).cd ((mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hAs))
    exact Finset.card_pos.1 (this ▸ Fintype.card_pos)
  obtain ⟨a, ha⟩ := hne
  refine k.mono fun z hz => ?_
  have := congrFun hz ⟨a, ha⟩
  linear_combination this

include hM hst hm2 in
theorem linearInChart {z₀ : V × V} (hz : ¬ OnMir cs z₀) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₀ c) {g : V × V → ℂ} (h : Fl χ st m z₀ g) : ∃ L : B → ℝ, ∀ᶠ z in 𝓝 z₀, g z = ∑ i, (L i : ℂ) * c z i := by
  obtain ⟨T, h⟩ := h
  obtain ⟨As, hAs⟩ := stc_ex hM χ hm2 hst z₀
  obtain ⟨S, hS⟩ := hc.up
  let L : B → ℝ := fun i => ∑ a ∈ As, T As a * S As a i
  refine ⟨L, oneStar hM χ hm2 hst hz hAs ⟨T, h⟩ (flatLinearForm hc hc.src L) ?_⟩
  filter_upwards [h, c.open_source.mem_nhds hc.src] with z a b hA
  rw [a As hA]
  simp only [L, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hS z b As hA x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include hM hst hm2 in
theorem continuationUnique {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)) {G G' : ℝ → V × V → ℂ} (h : FCt χ st m γ G) (h' : FCt χ st m γ G') (h0 : G 0 =ᶠ[𝓝 (γ 0)] G' 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, G t =ᶠ[𝓝 (γ t)] G' t := by
  refine RAYM.const_on isPreconnected_Icc (p := fun t => G t =ᶠ[𝓝 (γ t)] G' t) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) h0
  obtain ⟨T, hT⟩ := (h t ht).1
  obtain ⟨T', hT'⟩ := (h' t ht).1
  obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst (γ t)
  obtain ⟨_, _, c, hc, hsub, _⟩ := (flat4 hM χ hm2 hst (hr t ht)).2 A₀ hA₀
  filter_upwards [(h t ht).2, (h' t ht).2,
    (hγ t ht).eventually hT.eventually_nhds,
    (hγ t ht).eventually hT'.eventually_nhds,
    (hγ t ht).eventually (c.open_source.mem_nhds hc),
    self_mem_nhdsWithin] with t' a a' b b' d ht'
  constructor
  · intro e
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (γ t')
    have eq : G t =ᶠ[𝓝 (γ t')] G' t := a.symm.trans (e.trans a')
    have eT : ∀ v ∈ A, T A v = T' A v := fun v hv =>
      sameSlope hM χ hm2 hst (T := T) (T' := T') eq b b' hA hA hv hv
    refine oneStar hM χ hm2 hst (hr t ht) ((hsub _ d).2 A hA) ⟨T, hT⟩ ⟨T', hT'⟩ ?_
    filter_upwards [hT, hT'] with w hw hw' hwA
    rw [hw A hwA, hw' A hwA]
    exact Finset.sum_congr rfl fun v hv => by rw [eT v hv]
  · intro e
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (γ t')
    have ha := (hsub _ d).2 A hA
    have eT : ∀ v ∈ A, T A v = T' A v := fun v hv =>
      sameSlope hM χ hm2 hst (T := T) (T' := T') e hT hT' ha ha hv hv
    refine a.trans (EventuallyEq.trans ?_ a'.symm)
    refine oneStar hM χ hm2 hst (hr t' ht') hA ⟨T, b⟩ ⟨T', b'⟩ ?_
    filter_upwards [b, b'] with w hw hw' hwA
    rw [hw A hwA, hw' A hwA]
    exact Finset.sum_congr rfl fun v hv => by rw [eT v hv]

include hM hst hm2 in
theorem flatCoordinate {A : Finset Cl} {z₀ : V × V} (h : Inn χ st m A z₀) {a : Cl} (ha : a ∈ A) : Fl χ st m z₀ fun z => QU χ st m A z a := by
  obtain ⟨T4, hT, e, e0, e1, -⟩ := (flat4 hM χ hm2 hst (inn_off hM χ hm2 hst h)).2 A h.1
  refine ⟨fun _ b => if b = a then 1 else 0, ?_⟩
  filter_upwards [e.open_source.mem_nhds e0] with z hz A' hA'
  obtain rfl := inn_uniq hM χ hm2 hst h ((e1 z hz).2 A' hA')
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right hb]; simp) fun h => absurd ha h, ite_eq_left rfl]; simp

include hM hst hm2 in
theorem baseFacet : (OF cs χ st m : Set Cl) ∈ Fcs χ st m ∧ Function.Injective (vO cs χ st m) := by
  have e : ∀ l, vO cs χ st m l = Vp χ st m 0 m l := fun l => fixedVertex hM χ hm2 hst (by split_ifs <;> rfl)
  constructor
  · convert levelFacet hM χ (by omega) hst (Nat.zero_le m) le_rfl using 1
    ext v; simp [OF, e, eq_comm]
  · intro a b h; rw [e, e] at h; exact levelInjective hM χ hm2 hst 0 m (Nat.zero_le m) le_rfl h

include hM hst hm2 in
theorem baseInterior {z : V × V} (h : ∀ l, 0 < psiV χ st m z (vO cs χ st m l)) : Inn χ st m (OF cs χ st m) z := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  have h1 := hA
  rw [Stc_eq hM χ hm2 hst] at h1
  obtain ⟨A1, h1⟩ := h1
  have h2 : OF cs χ st m ⊆ A := fun a ha => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    by_contra hn; exact (h l).ne' (h1.2.1 _ hn)
  have h3 := Finset.eq_of_subset_of_card_le h2 (card_eq hM χ hm2 hst (stc_fac hM χ hm2 hst hA) (baseFacet hM χ hm2 hst).1).le
  exact ⟨h3 ▸ hA, fun a ha => by obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha; exact h l⟩

theorem baseMember (l : B) : vO cs χ st m l ∈ OF cs χ st m := Finset.mem_image_of_mem _ (Finset.mem_univ l)

include hM hst hm2 in
theorem stationary {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hi : ∀ t ∈ Icc (0 : ℝ) 1, Inn χ st m (OF cs χ st m) (γ t))
    (h : ∀ k, ∃ G, FCt χ st m γ G ∧ (G 0 =ᶠ[𝓝 (γ 0)] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m k)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, G t (γ t) = QU χ st m (OF cs χ st m) (γ 0) (vO cs χ st m k)) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 0 := fun t ht => by
  obtain ⟨p, -, -, h2⟩ := pt_ex hM χ hm2 hst (baseFacet hM χ hm2 hst).1
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have e : ∀ a : OF cs χ st m, QU χ st m (OF cs χ st m) (γ t) a = QU χ st m (OF cs χ st m) (γ 0) a := fun a => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 a.2
    obtain ⟨G, g1, g2, g3⟩ := h k
    have := continuationUnique hM χ hm2 hst hγ (fun t ht => inn_off hM χ hm2 hst (hi t ht)) g1 (G' := fun _ z => QU χ st m (OF cs χ st m) z (vO cs χ st m k)) (fun t ht => ⟨flatCoordinate hM χ hm2 hst (hi t ht) (baseMember χ k), Eventually.of_forall fun _ => EventuallyEq.rfl⟩) g2 t ht
    rw [← hk, ← g3 t ht]; exact this.self_of_nhds.symm
  let q : {q : OF cs χ st m → ℂ | ∀ a, 0 ≤ (q a).re} := ⟨fun a => QU χ st m (OF cs χ st m) (γ 0) a, fun a => by rw [QU_re']; exact ((hi 0 h00).2 a a.2).le⟩
  exact (h2 _ (hi t ht).1 q e).trans (h2 _ (hi 0 h00).1 q fun a => rfl).symm
include hM hst hm2 in
theorem continueAlong {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)) {g : V × V → ℂ} (hg : Fl χ st m (γ 0) g) : ∃ G, FCt χ st m γ G ∧ G 0 = g := by
  let p : ℝ → Prop := fun a => ∃ G : ℝ → V × V → ℂ, G 0 = g ∧ ∀ t ∈ Icc (0 : ℝ) a, Fl χ st m (γ t) (G t) ∧ ∀ᶠ t' in 𝓝[Icc 0 a] t, G t' =ᶠ[𝓝 (γ t')] G t
  have mono : ∀ {a b}, b ≤ a → p a → p b := fun {a b} hab ⟨G, h0, h⟩ => ⟨G, h0, fun t ht => ⟨(h t ⟨ht.1, ht.2.trans hab⟩).1, (h t ⟨ht.1, ht.2.trans hab⟩).2.filter_mono (nhdsWithin_mono _ (Set.Icc_subset_Icc_right hab))⟩⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, p t := by
    refine RAYM.const_on isPreconnected_Icc (p := p) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) ⟨fun _ => g, rfl, fun t ht => ?_⟩
    · obtain ⟨c, hc, -⟩ := ch_ex hM χ hm2 hst (hr t ht)
      obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ((hγ t ht).eventually (c.open_source.mem_nhds hc.src)))
      have ext : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist a t < δ → dist b t < δ → p a → p b := fun a ha b hb had hbd h => by
        rcases le_or_gt b a with hab | hab
        · exact mono hab h
        obtain ⟨G, h0, h⟩ := h
        have hsrc : ∀ u, a ≤ u → u ≤ b → γ u ∈ c.source := fun u h2 h3 => h1 (by
          rw [Real.dist_eq] at had hbd ⊢; rw [abs_lt] at *; constructor <;> linarith [had.1, hbd.2]) ⟨ha.1.trans h2, h3.trans hb.2⟩
        obtain ⟨L, hL⟩ := linearInChart hM χ hm2 hst (hr a ha) (c := c) ⟨hsrc a le_rfl hab.le, hc.dn, hc.up⟩ (h a ⟨ha.1, le_rfl⟩).1
        let l : V × V → ℂ := fun z => ∑ i, (L i : ℂ) * c z i
        refine ⟨fun u => if u ≤ a then G u else l, by dsimp only; rw [ite_eq_left ha.1]; exact h0, fun u hu => ?_⟩
        dsimp only
        rcases lt_trichotomy u a with hua | rfl | hua
        · refine ⟨by rw [ite_eq_left hua.le]; exact (h u ⟨hu.1, hua.le⟩).1, ?_⟩
          have h2 := eventually_nhdsWithin_iff.1 (h u ⟨hu.1, hua.le⟩).2
          filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hua), self_mem_nhdsWithin] with v e1 e2 e3
          rw [ite_eq_left (Set.mem_Iio.1 e2).le, ite_eq_left hua.le]; exact e1 ⟨e3.1, (Set.mem_Iio.1 e2).le⟩
        · refine ⟨by rw [ite_eq_left le_rfl]; exact (h u ⟨hu.1, le_rfl⟩).1, ?_⟩
          have h2 := eventually_nhdsWithin_iff.1 (h u ⟨hu.1, le_rfl⟩).2
          have h3 : ∀ᶠ v in 𝓝[Icc 0 b] u, l =ᶠ[𝓝 (γ v)] G u := (((hγ u ha).mono (Set.Icc_subset_Icc_right hb.2)).eventually hL.eventually_nhds).mono fun v hv => hv.mono fun z hz => hz.symm
          filter_upwards [mem_nhdsWithin_of_mem_nhds h2, h3, self_mem_nhdsWithin] with v e1 e2 e3
          rw [ite_eq_left (le_refl u)]
          split_ifs with e4
          · exact e1 ⟨e3.1, e4⟩
          · exact e2
        · refine ⟨by rw [ite_eq_right hua.not_ge]; exact flatLinearForm hc (hsrc u hua.le hu.2) L, ?_⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hua)] with v e
          rw [ite_eq_right (Set.mem_Ioi.1 e).not_ge, ite_eq_right hua.not_ge]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with t' h2 h3
      exact ⟨ext t' h3 t ht h2 (by rw [dist_self]; exact hδ), ext t ht t' h3 (by rw [dist_self]; exact hδ) h2⟩
    · have : t = 0 := le_antisymm ht.2 ht.1
      subst this; exact ⟨hg, Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  obtain ⟨G, h0, h⟩ := key 1 (Set.right_mem_Icc.2 zero_le_one)
  exact ⟨G, h, h0⟩

include hM hst hm2 in
theorem continuousValue {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)) {G : ℝ → V × V → ℂ} (h : FCt χ st m γ G) : ContinuousOn (fun t => G t (γ t)) (Icc 0 1) := fun t ht => by
  obtain ⟨c, hc, -⟩ := ch_ex hM χ hm2 hst (hr t ht)
  obtain ⟨L, hL⟩ := linearInChart hM χ hm2 hst (hr t ht) hc (h t ht).1
  have h1 : ContinuousAt (G t) (γ t) := by
    refine ContinuousAt.congr (f := fun z => ∑ i, (L i : ℂ) * c z i) ?_ (hL.mono fun z hz => hz.symm)
    have : ContinuousAt c (γ t) := c.continuousAt hc.src
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((continuous_apply i).continuousAt.comp this)
  have h2 : ContinuousWithinAt (fun t' => G t (γ t')) (Icc 0 1) t := h1.comp_continuousWithinAt (hγ t ht)
  exact h2.congr_of_eventuallyEq ((h t ht).2.mono fun t' h => h.self_of_nhds) rfl

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

include hM hst hm2 hH in
theorem infinitesimalTurn {z : V × V} (hz : ¬ OnMir cs z) : ∃ c, FCh χ st m z c ∧ ∀ᶠ s : ℝ in 𝓝 0, Rt χ m Φ' ((s : ℂ) * Complex.I) z ∈ c.source ∧ c (Rt χ m Φ' ((s : ℂ) * Complex.I) z) = Complex.exp ((s : ℂ) * Complex.I) • c z := by
  obtain ⟨Φ, hΦ, hP, -, -⟩ := restr hH
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  have hreg : Φ'.symm (tv cs z) ∈ Reg cs := by
    have h1 : tv cs z ∈ Reg cs := (reg_mir _).1 (by
      have : (toVC cs).symm (tv cs z) = z := (tv cs).symm_apply_apply _
      rw [this]; exact hz)
    intro t ht he
    refine h1 t ht ?_
    have := congrArg Φ' he
    rwa [hH.2.1, Homeomorph.apply_symm_apply] at this
  let e₀ : Reg cs := ⟨_, hreg⟩
  have hTT : ∀ τ : ℂ, TT Φ 1 (ex τ e₀) = Rt χ m Φ' (ka χ m * τ) z := fun τ => by
    rw [TT_eq, rm_val, ← hΦ, Rt_apply, mul_div_cancel_left₀ _ hk, ← tv_smul, one_smul]; rfl
  have hT0 : TT Φ 1 e₀ = z := by rw [← ex_zero e₀, hTT, mul_zero, Rt_zero]
  obtain ⟨c, c1, c2⟩ := loc_hom χ hM hm2 hst hP e₀
  rw [hT0] at c1 c2
  have t1 : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I / ka χ m) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => (s : ℂ) * Complex.I / ka χ m := by fun_prop
    have := this.tendsto 0; simpa using this
  refine ⟨c, c1, (t1.eventually c2).mono fun s hs => ?_⟩
  rwa [hTT, mul_div_cancel₀ _ hk] at hs

include hM hst hm2 hH in
theorem regularTurn {z : V × V} (hz : ¬ OnMir cs z) (t : ℝ) : ¬ OnMir cs (Rt χ m Φ' ((t : ℂ) * Complex.I) z) := by
  rintro ⟨w, hw, h1⟩
  refine hz ⟨w, hw, ?_⟩
  have h2 : FUSSRAY.wL cs w (Rt χ m Φ' ((t : ℂ) * Complex.I) z) = Rt χ m Φ' ((t : ℂ) * Complex.I) z := Prod.ext h1.1 h1.2
  have h3 := (rt_rot hM χ hm2 hst hH).grp t w z
  rw [h2] at h3
  have h4 := (Rt χ m Φ' ((t : ℂ) * Complex.I)).injective h3
  exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩

include hM hst hm2 hH in
theorem turnValue {z : V × V} (hz : ¬ OnMir cs z) (a : ℝ) {G : ℝ → V × V → ℂ} (h : FCt χ st m (fun t => Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z) G) :
    ∀ t ∈ Icc (0 : ℝ) 1, G t (Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z) = Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * G 0 z := by
  have hR := rt_rot hM χ hm2 hst hH
  have h00 : Rt χ m Φ' (((a * 0 : ℝ) : ℂ) * Complex.I) z = z := by rw [mul_zero]; exact hR.zero z
  refine RAYM.const_on isPreconnected_Icc (p := fun t => G t (Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z) = Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * G 0 z) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) (by rw [h00, mul_zero]; simp)
  have hr := regularTurn hM χ hm2 hst hH hz (a * t)
  obtain ⟨c, hc, hc2⟩ := infinitesimalTurn hM χ hm2 hst hH hr
  obtain ⟨L, hL⟩ := linearInChart hM χ hm2 hst hr hc (h t ht).1
  have t1 : Tendsto (fun t' : ℝ => a * (t' - t)) (𝓝[Icc 0 1] t) (𝓝 0) := by
    have : Continuous fun t' : ℝ => a * (t' - t) := by fun_prop
    have := this.tendsto t; simp only [sub_self, mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have hadd : ∀ t' : ℝ, Rt χ m Φ' (((a * (t' - t) : ℝ) : ℂ) * Complex.I) (Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z) = Rt χ m Φ' (((a * t' : ℝ) : ℂ) * Complex.I) z := fun t' => by
    rw [← Rt_add]; congr 2; push_cast; ring
  have t2 : Tendsto (fun t' : ℝ => Rt χ m Φ' (((a * t' : ℝ) : ℂ) * Complex.I) z) (𝓝[Icc 0 1] t) (𝓝 (Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z)) := by
    have : Continuous fun t' : ℝ => Rt χ m Φ' (((a * t' : ℝ) : ℂ) * Complex.I) z := (Rt_cont1 χ Φ' z).comp (by fun_prop)
    exact (this.tendsto t).mono_left nhdsWithin_le_nhds
  filter_upwards [(h t ht).2, t1.eventually hc2, t2.eventually hL] with t' e1 e2 e3
  have e4 : G t' (Rt χ m Φ' (((a * t' : ℝ) : ℂ) * Complex.I) z) = Complex.exp (((a * (t' - t) : ℝ) : ℂ) * Complex.I) * G t (Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z) := by
    rw [e1.self_of_nhds, e3, hL.self_of_nhds, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hadd t', e2.2, Pi.smul_apply, smul_eq_mul]; ring
  have e5 : Complex.exp (((a * t' : ℝ) : ℂ) * Complex.I) = Complex.exp (((a * (t' - t) : ℝ) : ℂ) * Complex.I) * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e4, e5, mul_assoc]
  exact mul_right_inj' (Complex.exp_ne_zero _)

include hM hst hm2 in
theorem basePoint : ∃ z, Inn χ st m (OF cs χ st m) z := by
  obtain ⟨p, -, h1, -⟩ := pt_ex hM χ hm2 hst (baseFacet hM χ hm2 hst).1
  refine ⟨p ⟨fun _ => 1, fun _ => by simp⟩, (h1 _).1, fun a ha => ?_⟩
  rw [← QU_re' χ st m (OF cs χ st m), (h1 _).2 ⟨a, ha⟩]; simp

theorem singletonOrder [Subsingleton B] (l : B) : χ.order = 2 := by
  have hall : ∀ j, j = l := fun j => Subsingleton.elim j l
  have he : ∀ {b : Bool}, χ.colour l ≠ b → χ.prod b = 1 := fun {b} h => by
    have e : (Finset.univ.filter fun j => χ.colour j = b) = ∅ := by ext j; rw [hall j]; simp [h]
    unfold Bicolouring.prod
    exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_empty _ _)
  have hs : ∀ {b : Bool}, χ.colour l = b → χ.prod b = cs.simple l := fun {b} h => by
    have e : (Finset.univ.filter fun j => χ.colour j = b) = {l} := by ext j; rw [hall j]; simp [h]
    unfold Bicolouring.prod
    exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
  unfold Bicolouring.order
  cases hc : χ.colour l
  · rw [he (b := true) (by rw [hc]; simp), one_mul, hs (b := false) hc]; exact F16.Glue.orderOf_simple cs l
  · rw [he (b := false) (by rw [hc]; simp), mul_one, hs (b := true) hc]; exact F16.Glue.orderOf_simple cs l

include hM hst hm2 in
theorem rankOneTurn [Subsingleton B] (l : B) : ∃ γ, IsLoop cs χ st m l γ := by
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  have hR := rt_rot hM χ hm2 hst hH
  obtain ⟨z, hz⟩ := basePoint hM χ hm2 hst
  have hr := inn_off hM χ hm2 hst hz
  let a : ℝ := Real.pi * (m + 1)
  let γ : ℝ → V × V := fun t => Rt χ m Φ' (((a * t : ℝ) : ℂ) * Complex.I) z
  have h00 : γ 0 = z := by show Rt χ m Φ' (((a * 0 : ℝ) : ℂ) * Complex.I) z = z; rw [mul_zero]; exact hR.zero z
  have hc : Continuous γ := (Rt_cont1 χ Φ' z).comp (by fun_prop)
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t) := fun t _ => regularTurn hM χ hm2 hst hH hr _
  refine ⟨γ, hc.continuousOn, hreg, fun t _ k hk => absurd (Subsingleton.elim k l) hk, by rw [h00]; exact hz, fun k => ?_, ?_⟩
  · obtain ⟨G, g1, g2⟩ := continueAlong hM χ hm2 hst hc.continuousOn hreg (g := fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m k)) (by rw [h00]; exact flatCoordinate hM χ hm2 hst hz (baseMember χ k))
    refine ⟨G, g1, by rw [g2], fun t ht => ?_⟩
    rw [ite_eq_left (Subsingleton.elim k l), h00]
    have := turnValue hM χ hm2 hst hH hr a g1 t ht
    rw [g2] at this; exact this
  · have hk : ka χ m = m + 1 := by unfold ka; rw [singletonOrder χ l]; push_cast; ring
    have h1 : FUSSRAY.wL cs (cs.simple l) (γ 1) = z := by
      apply (uM Φ').injective
      rw [uM_W χ hH, show γ 1 = Rt χ m Φ' (((a * 1 : ℝ) : ℂ) * Complex.I) z from rfl, uM_Rt]
      have e1 : Complex.exp (((a * 1 : ℝ) : ℂ) * Complex.I / ka χ m) = -1 := by
        rw [hk, show ((a * 1 : ℝ) : ℂ) * Complex.I / ((m + 1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by
          have : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          simp only [a]; push_cast; field_simp, Complex.exp_pi_mul_I]
      rw [e1, map_smul]
      obtain ⟨v, hv⟩ := (toVC cs).surjective (Φ'.symm (tv cs z))
      have e2 : uM Φ' z = vc cs (toVC cs v) := by rw [hv]; rfl
      rw [e2, LINEZ.gC_vc']
      have hs : ∀ x : V, ρ cs (cs.simple l) x = -x := fun x => by
        have e3 : x = x l • simpleRoot l := by
          ext j; rw [Subsingleton.elim j l]; simp [simpleRoot]
        rw [e3, map_smul, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]
        module
      funext j
      show (-1 : ℂ) • ((((ρ cs (cs.simple l) v.1) j : ℝ) : ℂ) + (((ρ cs (cs.simple l) v.2) j : ℝ) : ℂ) * Complex.I) = (v.1 j : ℂ) + (v.2 j : ℂ) * Complex.I
      rw [hs, hs]; simp; ring
    rw [h1]; exact hz
end Flat

section Desc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1
local notation "lkk" => lnk χ hm2 hP hs i κ τ 1

include hM hst hm2 in
theorem positiveNear {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z₀ (vO cs χ st m i)) : ∀ᶠ z in 𝓝 z₀, 0 < psiV χ st m z (vO cs χ st m i) :=
  (((crd_all hM χ hm2 hst).1 _).continuousAt).eventually (lt_mem_nhds hz)

include hF hW in
theorem chartRestriction {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (vO cs χ st m i)) (c : Fin r) {A : Finset Cl} (hA : z ∈ Stc χ st m A) :
    vO cs χ st m i ∈ A ∧ pzz c z ∈ Stc (pchi χ (P c)) (s' c) m (lkk c A) ∧ ∀ x ∈ lkk c A, QU (pchi χ (P c)) (s' c) m (lkk c A) (pzz c z) x = QU χ st m A z (ph cs i κ τ 1 c x) := by
  rw [Stc_eq hM χ hm2 hst] at hA
  obtain ⟨A', h⟩ := hA
  obtain ⟨h1, h2, h3⟩ := pz_at hM χ hm2 hst hP hs hF hW 1 c hz h
  refine ⟨h1, by rw [Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c)]; exact h2, fun x hx => ?_⟩
  rw [QU_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c), QU_eq hM χ hm2 hst]; exact h3 x hx

include hF hW in
theorem pullFlat {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z₀ (vO cs χ st m i)) (c : Fin r) {f : (P c →₀ ℝ) × (P c →₀ ℝ) → ℂ} (h : Fl (pchi χ (P c)) (s' c) m (pzz c z₀) f) : Fl χ st m z₀ fun z => f (pzz c z) := by
  obtain ⟨T, h⟩ := h
  have hc : ContinuousAt (pzz c) z₀ := (pz_cont hM χ hm2 hst hP hs hF hW 1 c).continuousAt (positiveNear hM χ hm2 hst hz)
  refine ⟨fun A a => ∑ x ∈ (lkk c A).filter (fun x => ph cs i κ τ 1 c x = a), T (lkk c A) x, ?_⟩
  filter_upwards [hc.eventually h, positiveNear hM χ hm2 hst hz] with z a b A hA
  obtain ⟨h1, h2, h3⟩ := chartRestriction hM χ hm2 hst hP hs hF hW b c hA
  have hA2 : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hA)
  rw [a _ h2, ← Finset.sum_fiberwise_of_maps_to (t := A) (g := ph cs i κ τ 1 c) fun x hx => (((lnkF_ok hM χ hm2 hst hP hs hF hW 1).one c).mem A hA2 h1 x hx).1]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
  rw [h3 y y1, y2]

local notation "V" => (B →₀ ℝ)

include hM hst hm2 in
theorem baseNear {z : V × V} (h : Inn χ st m (OF cs χ st m) z) :
    ∀ᶠ w in 𝓝 z, Inn χ st m (OF cs χ st m) w := by
  have hp : ∀ᶠ w in 𝓝 z, ∀ k, 0 < psiV χ st m w (vO cs χ st m k) :=
    eventually_all.2 fun k => positiveNear hM χ hm2 hst (h.2 _ (baseMember χ k))
  exact hp.mono fun w hw => baseInterior hM χ hm2 hst hw

include hM hst hm2 in
theorem supported {z : V × V} {v : Cl} (hv : 0 < psiV χ st m z v)
    {A : Finset Cl} (hA : z ∈ Stc χ st m A) : v ∈ A := by
  rw [Stc_eq hM χ hm2 hst] at hA
  obtain ⟨C, hc⟩ := hA
  by_contra hn
  exact hv.ne' (hc.2.1 _ hn)

include hM hm2 hst hP hs hL in
theorem baseMem (c : Fin r) (k : P c) (A : Finset Cl) :
    vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k ∈ lkk c A ↔
      vO cs χ st m k.1 ∈ A := by
  have hO := (mem_Fs (hP.irr c) (pchi χ (P c)) (by omega) (hs c)).2
    (baseFacet (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1
  unfold lnk
  rw [Finset.mem_filter, baseVertex hM χ hm2 hst hP hs hL]
  exact and_iff_right (PM.sub_V hO (baseMember _ k))

include hL in
theorem retainedWeight {z : V × V} (hz : 0 < psiV χ st m z (vO cs χ st m i))
    (c : Fin r) (k : P c) :
    psiV (pchi χ (P c)) (s' c) m (pzz c z)
        (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k) =
      psiV χ st m z (vO cs χ st m k.1) := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨_, hc, hq⟩ := chartRestriction hM χ hm2 hst hP hs hF hW hz c hA
  have he := baseMem hM χ hm2 hst hP hs hL c k A
  by_cases h : vO cs χ st m k.1 ∈ A
  · have e := congrArg Complex.re (hq _ (he.2 h))
    rwa [QU_re', QU_re', baseVertex hM χ hm2 hst hP hs hL] at e
  · rw [Stc_eq hM χ hm2 hst] at hA
    rw [Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c)] at hc
    obtain ⟨_, h₁⟩ := hA
    obtain ⟨_, h₂⟩ := hc
    exact (h₂.2.1 _ (mt he.mp h)).trans (h₁.2.1 _ h).symm

include hL in
theorem baseChart {z : V × V} (hz : Inn χ st m (OF cs χ st m) z) (c : Fin r) :
    Inn (pchi χ (P c)) (s' c) m (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) (pzz c z) ∧
    ∀ k : P c, QU (pchi χ (P c)) (s' c) m
      (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) (pzz c z)
      (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k) =
        QU χ st m (OF cs χ st m) z (vO cs χ st m k.1) := by
  have hv := hz.2 _ (baseMember χ i)
  have h := baseInterior (hP.irr c) (pchi χ (P c)) hm2 (hs c) (z := pzz c z) fun k => by
    rw [retainedWeight hM χ hm2 hst hP hs hL hF hW hv c k]
    exact hz.2 _ (baseMember χ k.1)
  refine ⟨h, fun k => ?_⟩
  obtain ⟨_, hc, hq⟩ := chartRestriction hM χ hm2 hst hP hs hF hW hv c hz.1
  have e := hq _ ((baseMem hM χ hm2 hst hP hs hL c k _).2 (baseMember χ k.1))
  rwa [inn_uniq (hP.irr c) (pchi χ (P c)) hm2 (hs c) h hc,
    baseVertex hM χ hm2 hst hP hs hL] at e

/- A prescribed multiplier for a continued coordinate. -/
def Tracks (χ : Bicolouring cs) (st : B → B) (m : ℕ) (k : B)
    (γ : ℝ → V × V) (d : ℝ → ℂ) : Prop :=
  ∃ G, FCt χ st m γ G ∧
    (G 0 =ᶠ[𝓝 (γ 0)] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m k)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, G t (γ t) =
      d t * QU χ st m (OF cs χ st m) (γ 0) (vO cs χ st m k)

include hL in
theorem trackIff {γ : ℝ → V × V} (hc : ContinuousOn γ (Icc 0 1))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 < psiV χ st m (γ t) (vO cs χ st m i))
    (h0 : Inn χ st m (OF cs χ st m) (γ 0))
    (c : Fin r) {δ : ℝ → (P c →₀ ℝ) × (P c →₀ ℝ)}
    (hc' : ContinuousOn δ (Icc 0 1)) (he : ∀ t ∈ Icc (0 : ℝ) 1, pzz c (γ t) = δ t)
    (k : P c) (d : ℝ → ℂ) :
    Tracks χ st m k.1 γ d ↔ Tracks (pchi χ (P c)) (s' c) m k δ d := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  let g := fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m k.1)
  let f := fun z => QU (pchi χ (P c)) (s' c) m
    (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) z
    (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k)
  have hinit : ∀ᶠ z in 𝓝 (γ 0), f (pzz c z) = g z :=
    (baseNear hM χ hm2 hst h0).mono fun z hz =>
      (baseChart hM χ hm2 hst hP hs hL hF hW hz c).2 k
  have e0 : f (δ 0) = g (γ 0) := by rw [← he 0 h00]; exact hinit.self_of_nhds
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (pzz c) (𝓝 (γ t)) (𝓝 (δ t)) := fun t ht => by
    rw [← he t ht]
    exact ((pz_cont hM χ hm2 hst hP hs hF hW 1 c).continuousAt
      (positiveNear hM χ hm2 hst (hv t ht))).tendsto
  have pull : ∀ H, FCt (pchi χ (P c)) (s' c) m δ H → H 0 =ᶠ[𝓝 (δ 0)] f →
      FCt χ st m γ (fun t z => H t (pzz c z)) ∧
      (fun z => H 0 (pzz c z)) =ᶠ[𝓝 (γ 0)] g := by
    intro H hH hH0
    refine ⟨fun t ht => ⟨pullFlat hM χ hm2 hst hP hs hF hW (hv t ht) c (f := H t) ?_, ?_⟩, ?_⟩
    · rw [he t ht]
      exact (hH t ht).1
    · filter_upwards [(hH t ht).2, self_mem_nhdsWithin] with t' e ht'
      exact (hp t' ht').eventually e
    · filter_upwards [(hp 0 h00).eventually hH0, hinit] with z e e'
      exact e.trans e'
  constructor
  · rintro ⟨G, hG, hG0, hGval⟩
    have hr' : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir (pcs cs (P c)) (δ t) := fun t ht => by
      rw [← he t ht]
      exact fun h => hr t ht ((mirrorCriterion hM χ hm2 hst hP hs hF hW (hv t ht)).2 ⟨c, h⟩)
    have hf : Fl (pchi χ (P c)) (s' c) m (δ 0) f := by
      rw [← he 0 h00]
      exact flatCoordinate (hP.irr c) (pchi χ (P c)) hm2 (hs c)
        (baseChart hM χ hm2 hst hP hs hL hF hW h0 c).1 (baseMember _ k)
    obtain ⟨H, hH, hH0⟩ := continueAlong (hP.irr c) (pchi χ (P c)) hm2 (hs c) hc' hr' hf
    have eH : H 0 =ᶠ[𝓝 (δ 0)] f := by rw [hH0]
    obtain ⟨h₁, h₂⟩ := pull H hH eH
    have hu := continuationUnique hM χ hm2 hst hc hr hG h₁ (hG0.trans h₂.symm)
    refine ⟨H, hH, eH, fun t ht => ?_⟩
    change H t (δ t) = d t * f (δ 0)
    have e : G t (γ t) = H t (pzz c (γ t)) := (hu t ht).self_of_nhds
    rw [he t ht] at e
    rw [e0, ← e]
    exact hGval t ht
  · rintro ⟨H, hH, hH0, hHval⟩
    obtain ⟨h₁, h₂⟩ := pull H hH hH0
    refine ⟨_, h₁, h₂, fun t ht => ?_⟩
    change H t (pzz c (γ t)) = d t * g (γ 0)
    rw [he t ht, ← e0]
    exact hHval t ht

include hL in
theorem projectLoop {l : B} (hl : l ≠ i) {γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)} (h : IsLoop cs χ st m l γ) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < psiV χ st m (γ t) (vO cs χ st m i)) ∧
    ∀ c, (∀ hc : l ∈ P c, IsLoop (pcs cs (P c)) (pchi χ (P c)) (s' c) m ⟨l, hc⟩ fun t => pzz c (γ t)) ∧ (l ∉ P c → ∀ t ∈ Icc (0 : ℝ) 1, pzz c (γ t) = pzz c (γ 0)) := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 < psiV χ st m (γ t) (vO cs χ st m i) := fun t ht => h.way t ht i hl.symm
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  refine ⟨hv, fun c => ?_⟩
  have hcont : ContinuousOn (fun t => pzz c (γ t)) (Icc 0 1) := (pz_cont hM χ hm2 hst hP hs hF hW 1 c).comp h.cont hv
  have hin := baseChart hM χ hm2 hst hP hs hL hF hW h.ini c
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir (pcs cs (P c)) (pzz c (γ t)) := fun t ht h1 => h.reg t ht ((mirrorCriterion hM χ hm2 hst hP hs hF hW (hv t ht)).2 ⟨c, h1⟩)
  have hturn : ∀ k : P c, ∃ G, FCt (pchi χ (P c)) (s' c) m (fun t => pzz c (γ t)) G ∧ (G 0 =ᶠ[𝓝 (pzz c (γ 0))] fun z => QU (pchi χ (P c)) (s' c) m (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) z (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G t (pzz c (γ t)) = (if k.1 = l then Complex.exp ((Real.pi * (m + 1) * t : ℝ) * Complex.I) else 1) * QU (pchi χ (P c)) (s' c) m (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) (pzz c (γ 0)) (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k) := fun k => by
    exact (trackIff hM χ hm2 hst hP hs hL hF hW h.cont h.reg hv h.ini c
      hcont (fun _ _ => rfl) k
      (fun t => if k.1 = l then Complex.exp ((Real.pi * (m + 1) * t : ℝ) * Complex.I) else 1)).mp
      (h.turn k.1)
  constructor
  · intro hc
    refine ⟨hcont, hreg, fun t ht k hk => ?_, hin.1, fun k => ?_, ?_⟩
    · have := h.way t ht k.1 fun h => hk (Subtype.ext h)
      rw [retainedWeight hM χ hm2 hst hP hs hL hF hW (hv t ht) c k]; exact this
    · obtain ⟨G, g1, g2, g3⟩ := hturn k
      refine ⟨G, g1, g2, fun t ht => ?_⟩
      rw [g3 t ht]
      by_cases hk : k = ⟨l, hc⟩
      · rw [ite_eq_left hk, ite_eq_left (congrArg Subtype.val hk)]
      · rw [ite_eq_right hk, ite_eq_right fun h => hk (Subtype.ext h)]
    · have hw : cs.simple l ∈ F16.parabolic cs {j | j ≠ i} := Subgroup.subset_closure ⟨l, hl, rfl⟩
      obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
      have a := pz_n hM χ hm2 hst hP hs hF hW ((LINKM.fix_om hM χ i _).2 hw) hu 1 (hv 1 h1)
      rw [show (1 : W) * cs.simple l * 1⁻¹ = cs.simple l by group] at a
      have hu1 : u c = (pcs cs (P c)).simple ⟨l, hc⟩ := by
        refine F16.Glue.geometricRepresentation_injective (pcs cs (P c)) (LinearMap.ext fun x => FUSSLINK.em_inj (P c) ?_)
        rw [← hu c x]; exact FUSSLINK.rep_simple (cs := cs) (K := P c) ⟨l, hc⟩ x
      have b := a.2 c
      rw [hu1] at b
      show Inn _ _ _ _ (FUSSRAY.wL (pcs cs (P c)) ((pcs cs (P c)).simple ⟨l, hc⟩) (pzz c (γ 1)))
      rw [← b]
      exact (baseChart hM χ hm2 hst hP hs hL hF hW h.fin c).1
  · intro hc
    have hne : ∀ k : P c, k.1 ≠ l := fun k h => hc (h ▸ k.2)
    refine stationary (hP.irr c) (pchi χ (P c)) hm2 (hs c) hcont (fun t ht => baseInterior (hP.irr c) (pchi χ (P c)) hm2 (hs c) fun k => ?_) fun k => ?_
    · have := h.way t ht k.1 (hne k)
      rw [retainedWeight hM χ hm2 hst hP hs hL hF hW (hv t ht) c k]; exact this
    · obtain ⟨G, g1, g2, g3⟩ := hturn k
      exact ⟨G, g1, g2, fun t ht => by rw [g3 t ht, ite_eq_right (hne k), one_mul]⟩
end Desc

section Last
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem proj_full_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    ∃ (e : ∀ c, Vx (P c) → Vx B) (Lk : ∀ c, Finset (Vx B) → Finset (Vx (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)),
      ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧

      (∀ c (k : P c), e c (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k) = vO cs χ st m k.1) ∧
      (∀ z, Inn χ st m (OF cs χ st m) z → ∀ c, Inn (pchi χ (P c)) (s' c) m (OF (pcs cs (P c)) (pchi χ (P c)) (s' c) m) (Pv z c)) ∧

      ∀ l, l ≠ i → ∀ γ, IsLoop cs χ st m l γ → (∀ t ∈ Icc (0 : ℝ) 1, 0 < psiV χ st m (γ t) (LINKM.vt χ st m i (1 : W)) ∧ ¬ OnMir cs (γ t)) ∧
        ∀ c, (∀ hc : l ∈ P c, IsLoop (pcs cs (P c)) (pchi χ (P c)) (s' c) m ⟨l, hc⟩ fun t => Pv (γ t) c) ∧ (l ∉ P c → ∀ t ∈ Icc (0 : ℝ) 1, Pv (γ t) c = Pv (γ 0) c) := by
  obtain ⟨-, h⟩ := LINKM.unitProof_LINKM B W M cs hM χ m (by omega) st hst
  obtain ⟨κ, τ, hL, -, hF, hW⟩ := h i r P hP s' hs
  refine ⟨ph cs i κ τ 1, fun c A => lnk χ hm2 hP hs i κ τ 1 c A,
    fun z c => pz hM χ hm2 hst hP hs hF hW 1 c z,
    projW_new cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW,
    baseVertex hM χ hm2 hst hP hs hL, fun z hz c =>
      (baseChart hM χ hm2 hst hP hs hL hF hW hz c).1, ?_⟩
  intro l hl γ hγ
  obtain ⟨h₁, h₂⟩ := projectLoop hM χ hm2 hst hP hs hL hF hW hl hγ
  exact ⟨fun t ht => ⟨h₁ t ht, hγ.reg t ht⟩, h₂⟩
end Last

section Step
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1
local notation "lkk" => lnk χ hm2 hP hs i κ τ 1
local notation "V" => (B →₀ ℝ)

include hL in
theorem positiveUp {z : V × V} (hz : 0 < psiV χ st m z (vO cs χ st m i))
    (c : Fin r) (k : P c) (h : 0 < psiV (pchi χ (P c)) (s' c) m (pzz c z)
      (vO (pcs cs (P c)) (pchi χ (P c)) (s' c) m k)) :
    0 < psiV χ st m z (vO cs χ st m k.1) := by
  rwa [retainedWeight hM χ hm2 hst hP hs hL hF hW hz c k] at h

/- Lifting a chain back to the original star, with the same retained
coordinates, applies to every point of a single fibre. -/
include hM hm2 hst hP hs hF hW in
theorem commonStars {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (vO cs χ st m i)) (hz' : 0 < psiV χ st m z' (vO cs χ st m i)) (he : ∀ c, pzz c z = pzz c z') {A : Finset Cl} (hA : z ∈ Stc χ st m A) :
    z' ∈ Stc χ st m A ∧ ∀ a ∈ A, a ≠ vO cs χ st m i → QU χ st m A z' a = QU χ st m A z a := by
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hA)
  have k := fun c => chartRestriction hM χ hm2 hst hP hs hF hW hz c hA
  have hv := supported hM χ hm2 hst hz hA
  have h2 : z' ∈ Stc χ st m A := by
    rw [Stc_eq hM χ hm2 hst]
    exact at_of_lnk hM χ hm2 hst hP hs hF hW 1 hz' hAF hv fun c => by
      have := (k c).2.1
      rw [Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c), he c] at this; exact this
  refine ⟨h2, fun a ha hne => ?_⟩
  obtain ⟨c, x, hx, rfl⟩ := (lnkF_ok hM χ hm2 hst hP hs hF hW 1).sur A hAF hv a ha hne
  rw [← (k c).2.2 x hx, he c]
  exact ((chartRestriction hM χ hm2 hst hP hs hF hW hz' c h2).2.2 x hx).symm

/- The coefficient of the retained positive vertex is independent of
the incident star by the ray calculation. It is locally constant along
a continuation, since nearby incident stars are incident at the centre. -/
include hM hm2 hst in
theorem unitSlope {γ : ℝ → V × V} {G : ℝ → V × V → ℂ}
    (hc : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 < psiV χ st m (γ t) (vO cs χ st m i))
    (h0 : Inn χ st m (OF cs χ st m) (γ 0)) (hg : FCt χ st m γ G)
    (he : G 0 = fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m i)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ T, PLZ5.Rep χ st m (γ t) (G t) T ∧
      ∀ᶠ z in 𝓝 (γ t), ∀ A, z ∈ Stc χ st m A → T A (vO cs χ st m i) = 1 := by
  let v := vO cs χ st m i
  let good : ℝ → Prop := fun t => ∃ T, PLZ5.Rep χ st m (γ t) (G t) T ∧
    ∀ᶠ z in 𝓝 (γ t), ∀ A, z ∈ Stc χ st m A → T A v = 1
  refine RAYM.const_on isPreconnected_Icc (p := good) (fun t ht => ?_)
    (Set.left_mem_Icc.2 zero_le_one) ?_
  · obtain ⟨T, hT⟩ := (hg t ht).1
    obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst (γ t)
    obtain ⟨_, _, e, he₀, hsub, _⟩ := (flat4 hM χ hm2 hst (hr t ht)).2 A₀ hA₀
    have same : ∀ᶠ z in 𝓝 (γ t), ∀ A, z ∈ Stc χ st m A → T A v = T A₀ v := by
      filter_upwards [e.open_source.mem_nhds he₀] with z hz A hA
      have hA' := (hsub _ hz).2 A hA
      exact sameSlope hM χ hm2 hst (z := γ t) (g := G t) (g' := G t) (T := T) (T' := T) EventuallyEq.rfl
        hT hT hA' hA₀ (supported hM χ hm2 hst (hv t ht) hA')
        (supported hM χ hm2 hst (hv t ht) hA₀)
    have test : ∀ u ∈ Icc (0 : ℝ) 1, PLZ5.Rep χ st m (γ u) (G u) T →
        (∀ᶠ z in 𝓝 (γ u), ∀ A, z ∈ Stc χ st m A → T A v = T A₀ v) →
        (good u ↔ T A₀ v = 1) := by
      intro u hu hU hs'
      constructor
      · rintro ⟨S, hS, h₁⟩
        obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (γ u)
        have hm := supported hM χ hm2 hst (hv u hu) hA
        have h₂ := sameSlope hM χ hm2 hst (z := γ u) (g := G u) (g' := G u) EventuallyEq.rfl hU hS hA hA hm hm
        exact (hs'.self_of_nhds A hA).symm.trans (h₂.trans (h₁.self_of_nhds A hA))
      · intro h
        exact ⟨T, hU, hs'.mono fun _ hz A hA => (hz A hA).trans h⟩
    filter_upwards [(hg t ht).2, (hc t ht).eventually hT.eventually_nhds,
      (hc t ht).eventually same.eventually_nhds, self_mem_nhdsWithin] with u h₁ h₂ h₃ hu
    have hU : PLZ5.Rep χ st m (γ u) (G u) T := by
      unfold PLZ5.Rep
      filter_upwards [h₁, h₂] with z hz hz'
      rw [hz]
      exact hz'
    exact (test u hu hU h₃).trans (test t ht hT same).symm
  · refine ⟨fun _ b => if b = v then 1 else 0, ?_,
      Eventually.of_forall fun z A _ => ite_eq_left rfl⟩
    unfold PLZ5.Rep
    filter_upwards [baseNear hM χ hm2 hst h0] with z hz A hA
    obtain rfl := inn_uniq hM χ hm2 hst hz hA
    rw [he, Finset.sum_eq_single v (fun b _ hb => by rw [ite_eq_right hb]; simp)
      (fun h => absurd (baseMember χ i) h), ite_eq_left rfl]
    simp [v]

/- Lift the one moving factor. All other components start in the
initial chart and remain constant. -/
include hM hm2 hst hP hs hL hF hW in
theorem liftTurn {l : B} (hl : l ≠ i) {c₀ : Fin r} (hc₀ : l ∈ P c₀) {γ' : ℝ → (P c₀ →₀ ℝ) × (P c₀ →₀ ℝ)} (h' : IsLoop (pcs cs (P c₀)) (pchi χ (P c₀)) (s' c₀) m ⟨l, hc₀⟩ γ') : ∃ γ, IsLoop cs χ st m l γ := by
  classical
  obtain ⟨y, s, y1, y2, -, s1, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  choose q₀ hq₀ using fun d => basePoint (hP.irr d) (pchi χ (P d)) hm2 (hs d)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hcov : ∀ k, k ≠ i → ∃ d, k ∈ P d := fun k hk => (hP.cover k).1 (by simpa using hk)
  let q : ℝ → ∀ d, (P d →₀ ℝ) × (P d →₀ ℝ) := fun t => Function.update q₀ c₀ (γ' t)
  have qc : ∀ t, q t c₀ = γ' t := fun t => Function.update_self _ _ _
  have qd : ∀ t d, d ≠ c₀ → q t d = q₀ d := fun t d hd => Function.update_of_ne hd _ _
  have hne : ∀ d, d ≠ c₀ → ∀ k : P d, k.1 ≠ l := fun d hd k hk => Set.disjoint_left.1 (hP.disj d c₀ hd) k.2 (hk ▸ hc₀)
  have hq : ContinuousOn q (Icc 0 1) := continuousOn_pi.2 fun d => by
    by_cases hd : d = c₀
    · subst hd; exact h'.cont.congr fun t _ => qc t
    · exact continuousOn_const.congr fun t _ => qd t d hd
  have qreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, ¬ OnMir (pcs cs (P d)) (q t d) := fun t ht d => by
    by_cases hd : d = c₀
    · subst hd; rw [qc]; exact h'.reg t ht
    · rw [qd t d hd]; exact inn_off (hP.irr d) (pchi χ (P d)) hm2 (hs d) (hq₀ d)
  have qpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, ∀ k : P d, k.1 ≠ l → 0 < psiV (pchi χ (P d)) (s' d) m (q t d) (vO (pcs cs (P d)) (pchi χ (P d)) (s' d) m k) := fun t ht d k hk => by
    by_cases hd : d = c₀
    · subst hd; rw [qc]; exact h'.way t ht k fun h => hk (congrArg Subtype.val h)
    · rw [qd t d hd]; exact (hq₀ d).2 _ (baseMember _ k)
  have qini : ∀ d, Inn (pchi χ (P d)) (s' d) m (OF (pcs cs (P d)) (pchi χ (P d)) (s' d) m) (q 0 d) := fun d => by
    by_cases hd : d = c₀
    · subst hd; rw [qc]; exact h'.ini
    · rw [qd 0 d hd]; exact hq₀ d
  have qturn : ∀ d, ∀ k : P d, ∃ G, FCt (pchi χ (P d)) (s' d) m (fun t => q t d) G ∧ (G 0 =ᶠ[𝓝 (q 0 d)] fun z => QU (pchi χ (P d)) (s' d) m (OF (pcs cs (P d)) (pchi χ (P d)) (s' d) m) z (vO (pcs cs (P d)) (pchi χ (P d)) (s' d) m k)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G t (q t d) = (if k.1 = l then Complex.exp ((Real.pi * (m + 1) * t : ℝ) * Complex.I) else 1) * QU (pchi χ (P d)) (s' d) m (OF (pcs cs (P d)) (pchi χ (P d)) (s' d) m) (q 0 d) (vO (pcs cs (P d)) (pchi χ (P d)) (s' d) m k) := fun d k => by
    by_cases hd : d = c₀
    · subst hd
      obtain ⟨G, g1, g2, g3⟩ := h'.turn k
      have e : (fun t => q t d) = γ' := funext qc
      rw [e, qc]
      refine ⟨G, g1, g2, fun t ht => ?_⟩
      rw [qc, g3 t ht]
      by_cases hk : k = ⟨l, hc₀⟩
      · rw [ite_eq_left hk, ite_eq_left (congrArg Subtype.val hk)]
      · rw [ite_eq_right hk, ite_eq_right fun h => hk (Subtype.ext h)]
    · have e : (fun t => q t d) = fun _ => q₀ d := funext fun t => qd t d hd
      rw [e, qd 0 d hd]
      exact ⟨fun _ z => QU (pchi χ (P d)) (s' d) m (OF (pcs cs (P d)) (pchi χ (P d)) (s' d) m) z (vO (pcs cs (P d)) (pchi χ (P d)) (s' d) m k), fun t _ => ⟨flatCoordinate (hP.irr d) (pchi χ (P d)) hm2 (hs d) (hq₀ d) (baseMember _ k), Eventually.of_forall fun _ => EventuallyEq.rfl⟩, EventuallyEq.rfl, fun t _ => by rw [qd t d hd, ite_eq_right (hne d hd k), one_mul]⟩

  have lift : ∀ Y : ℝ → ℂ, ContinuousOn Y (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, 0 < (Y t).re) →
      ContinuousOn (fun t => s (q t, Y t)) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < psiV χ st m (s (q t, Y t)) (vO cs χ st m i) ∧ (∀ d, pzz d (s (q t, Y t)) = q t d) ∧ y (s (q t, Y t)) = Y t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (s (q t, Y t))) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, k ≠ l → 0 < psiV χ st m (s (q t, Y t)) (vO cs χ st m k)) ∧ Inn χ st m (OF cs χ st m) (s (q 0, Y 0)) := fun Y hY hY0 => by
    have a := fun t ht => s2 (q t, Y t) (hY0 t ht)
    refine ⟨s1.comp (hq.prodMk hY) fun t ht => hY0 t ht, a, fun t ht h => ?_, fun t ht k hk => ?_, baseInterior hM χ hm2 hst fun k => ?_⟩
    · obtain ⟨d, hd⟩ := (mirrorCriterion hM χ hm2 hst hP hs hF hW (a t ht).1).1 h
      rw [(a t ht).2.1 d] at hd; exact qreg t ht d hd
    · by_cases hki : k = i
      · subst hki; exact (a t ht).1
      · obtain ⟨d, hd⟩ := hcov k hki
        exact positiveUp hM χ hm2 hst hP hs hL hF hW (a t ht).1 d ⟨k, hd⟩ (by rw [(a t ht).2.1 d]; exact qpos t ht d ⟨k, hd⟩ hk)
    · by_cases hki : k = i
      · subst hki; exact (a 0 h00).1
      · obtain ⟨d, hd⟩ := hcov k hki
        exact positiveUp hM χ hm2 hst hP hs hL hF hW (a 0 h00).1 d ⟨k, hd⟩ (by rw [(a 0 h00).2.1 d]; exact (qini d).2 _ (baseMember _ _))

  obtain ⟨u1, u2, u3, u4, u5⟩ := lift (fun _ => 1) continuousOn_const fun t _ => by simp
  let γ₁ : ℝ → (B →₀ ℝ) × (B →₀ ℝ) := fun t => s (q t, 1)
  obtain ⟨G₁, g1, g2⟩ := continueAlong hM χ hm2 hst (γ := γ₁) u1 u3 (g := fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m i)) (flatCoordinate hM χ hm2 hst u5 (baseMember χ i))
  let f : ℝ → ℂ := fun t => G₁ t (γ₁ t)
  have hf : ContinuousOn f (Icc 0 1) := continuousValue hM χ hm2 hst u1 u3 g1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hone := unitSlope hM χ hm2 hst (i := i) (γ := γ₁) u1 u3
    (fun t ht => (u2 t ht).1) u5 g1 g2
  -- Choose the constant high enough for the entire compact path.
  let Y : ℝ → ℂ := fun t => ((C + 1 : ℝ) : ℂ) - f t
  have hY : ContinuousOn Y (Icc 0 1) := continuousOn_const.sub hf
  have hY0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (Y t).re := fun t ht => by
    have h := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hC t ht))).2
    show 0 < (((C + 1 : ℝ) : ℂ) - f t).re
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  obtain ⟨w1, w2, w3, w4, w5⟩ := lift Y hY hY0
  let γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ) := fun t => s (q t, Y t)
  let J : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) := fun w => s (fun d => pzz d w, 1)
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hJ0 : ∀ t ∈ Icc (0 : ℝ) 1, J (γ t) = γ₁ t := fun t ht => by
    show s (_, 1) = s (_, 1); rw [show (fun d => pzz d (γ t)) = q t from funext (w2 t ht).2.1]
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto J (𝓝 (γ t)) (𝓝 (γ₁ t)) := fun t ht => by
    have a1 : ContinuousAt (fun w => ((fun d => pzz d w, 1) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ)) (γ t) := (continuousAt_pi.2 fun d => (pz_cont hM χ hm2 hst hP hs hF hW 1 d).continuousAt (positiveNear hM χ hm2 hst (w2 t ht).1)).prodMk continuousAt_const
    have a2 : ContinuousAt J (γ t) := ContinuousAt.comp (g := s) (s1.continuousAt (ho.mem_nhds (by show 0 < (1 : ℂ).re; simp))) a1
    have := a2.tendsto; rwa [hJ0 t ht] at this

  have hJA : ∀ w, 0 < psiV χ st m w (vO cs χ st m i) → ∀ A, w ∈ Stc χ st m A → vO cs χ st m i ∈ A ∧ J w ∈ Stc χ st m A ∧ (∀ a ∈ A, a ≠ vO cs χ st m i → QU χ st m A (J w) a = QU χ st m A w a) ∧ QU χ st m A w (vO cs χ st m i) = y w + QU χ st m A (J w) (vO cs χ st m i) - 1 := fun w hw A hA => by
    obtain ⟨b1, b2, b3⟩ := s2 (fun d => pzz d w, 1) (by simp)
    obtain ⟨d1, d2⟩ := commonStars hM χ hm2 hst hP hs hF hW hw b1 (fun c => (b2 c).symm) hA
    have hvA := supported hM χ hm2 hst hw hA
    have hv := hA
    have hv1 := d1
    rw [Stc_eq hM χ hm2 hst] at hv hv1
    obtain ⟨A1, hv⟩ := hv
    obtain ⟨A2, hv1⟩ := hv1
    have e1 := (y2 w hw).2 A A1 hv
    have e2 := (y2 _ b1).2 A A2 hv1
    rw [← QU_eq hM χ hm2 hst] at e1 e2
    rw [show (fun c => pzz c (s (fun d => pzz d w, 1))) = fun c => pzz c w from funext b2, b3] at e2
    have e2' : QU χ st m A (J w) (vO cs χ st m i) = _ := e2
    exact ⟨hvA, d1, d2, by rw [e1, e2']; ring⟩
  have hO := baseNear hM χ hm2 hst w5
  refine ⟨γ, w1, w3, w4, w5, fun k => ?_, baseInterior hM χ hm2 hst fun k => ?_⟩
  · by_cases hki : k = i
    · subst hki
      let G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ := fun t w => y w + G₁ t (J w) - 1
      have hG0 : ∀ w, Inn χ st m (OF cs χ st m) w → G 0 w = QU χ st m (OF cs χ st m) w (vO cs χ st m k) := fun w hw => by
        show y w + G₁ 0 (J w) - 1 = _
        rw [g2, (hJA w (hw.2 _ (baseMember χ k)) _ hw.1).2.2.2]
      have hGt : ∀ t ∈ Icc (0 : ℝ) 1, G t (γ t) = Y t + f t - 1 := fun t ht => by
        show y (γ t) + G₁ t (J (γ t)) - 1 = _
        rw [hJ0 t ht, (w2 t ht).2.2]
      refine ⟨G, fun t ht => ⟨?_, ?_⟩, hO.mono hG0, fun t ht => ?_⟩
      · obtain ⟨T, t1, t2⟩ := hone t ht
        refine ⟨T, ?_⟩
        filter_upwards [(hJ t ht).eventually t1, (hJ t ht).eventually t2, positiveNear hM χ hm2 hst (w2 t ht).1] with w a1 a2 a3 A hA
        obtain ⟨c1, c2, c3, c4⟩ := hJA w a3 A hA
        show y w + G₁ t (J w) - 1 = _
        rw [a1 A c2, ← Finset.add_sum_erase A _ c1, ← Finset.add_sum_erase A (fun a => (T A a : ℂ) * QU χ st m A w a) c1, a2 A c2, c4,
          Finset.sum_congr rfl fun a ha => by rw [c3 a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)]]
        push_cast; ring
      · filter_upwards [(g1 t ht).2, self_mem_nhdsWithin] with t' a1 ht'
        filter_upwards [(hJ t' ht').eventually a1] with w e
        show y w + G₁ t' (J w) - 1 = y w + G₁ t (J w) - 1
        rw [e]
      · rw [ite_eq_right hl.symm, one_mul, ← hG0 _ w5]
        rw [hGt t ht, show G 0 (s (q 0, Y 0)) = Y 0 + f 0 - 1 from hGt 0 h00]
        simp only [Y, sub_add_cancel]
    · obtain ⟨d, hd⟩ := hcov k hki
      have cq : ContinuousOn (fun t => q t d) (Icc 0 1) := continuousOn_pi.1 hq d
      exact (trackIff hM χ hm2 hst hP hs hL hF hW (γ := γ) w1 w3
        (fun t ht => (w2 t ht).1) w5 d cq (fun t ht => (w2 t ht).2.1 d) ⟨k, hd⟩
        (fun t => if k = l then Complex.exp ((Real.pi * (m + 1) * t : ℝ) * Complex.I) else 1)).mpr
        (qturn d ⟨k, hd⟩)
  · have hw : cs.simple l ∈ F16.parabolic cs {j | j ≠ i} := Subgroup.subset_closure ⟨l, hl, rfl⟩
    obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
    have a := pz_n hM χ hm2 hst hP hs hF hW ((LINKM.fix_om hM χ i _).2 hw) hu 1 (w2 1 h11).1
    rw [show (1 : W) * cs.simple l * 1⁻¹ = cs.simple l by group] at a
    have hv : 0 < psiV χ st m (FUSSRAY.wL cs (cs.simple l) (γ 1)) (vO cs χ st m i) := by rw [show psiV χ st m (FUSSRAY.wL cs (cs.simple l) (γ 1)) (vO cs χ st m i) = _ from a.1]; exact (w2 1 h11).1
    by_cases hki : k = i
    · subst hki; exact hv
    · obtain ⟨d, hd⟩ := hcov k hki
      refine positiveUp hM χ hm2 hst hP hs hL hF hW hv d ⟨k, hd⟩ ?_
      rw [show pzz d (FUSSRAY.wL cs (cs.simple l) (γ 1)) = _ from a.2 d, (w2 1 h11).2.1 d]
      by_cases hdc : d = c₀
      · subst hdc
        have hu1 : u d = (pcs cs (P d)).simple ⟨l, hc₀⟩ := by
          refine F16.Glue.geometricRepresentation_injective (pcs cs (P d)) (LinearMap.ext fun x => FUSSLINK.em_inj (P d) ?_)
          rw [← hu d x]; exact FUSSLINK.rep_simple (cs := cs) (K := P d) ⟨l, hc₀⟩ x
        rw [hu1, qc]; exact h'.fin.2 _ (baseMember _ _)
      · have hu1 : u d = 1 := by
          refine F16.Glue.geometricRepresentation_injective (pcs cs (P d)) (LinearMap.ext fun x => FUSSLINK.em_inj (P d) ?_)
          rw [← hu d x, F16.Glue.geometricRepresentation_simple_apply, hP.orth_simple (Ne.symm hdc) hc₀, map_one]; simp
        rw [hu1, qd 1 d hdc]
        have : FUSSRAY.wL (pcs cs (P d)) 1 (q₀ d) = q₀ d := by unfold FUSSRAY.wL; rw [map_one]; rfl
        rw [this]; exact (hq₀ d).2 _ (baseMember _ _)
end Step

section Final
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem turnInduction (n : ℕ) : ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (l : B), Fintype.card B = n → ∃ γ, IsLoop cs χ st m l γ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ _ M cs hM χ m hm2 st hst l hn
    by_cases h1 : ∃ i, i ≠ l
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M {i}
      choose s' hs hu using fun c => (FIVEFLIPS.unitProof_FIVEFLIPS2 (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm2).1
      obtain ⟨-, h⟩ := LINKM.unitProof_LINKM B W M cs hM χ m (by omega) st hst
      obtain ⟨κ, τ, hL, -, hF, hW⟩ := h i r P hP s' hs
      obtain ⟨c, hc⟩ := (hP.cover l).1 (by simpa using hi.symm)
      have hlt : Fintype.card (P c) < n := by
        rw [← hn]
        refine Fintype.card_subtype_lt (x := i) fun hi' => ?_
        exact (hP.cover i).2 ⟨c, hi'⟩ (by simp)
      obtain ⟨γ', h'⟩ := ih _ (by convert hlt) (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm2 (s' c) (hs c) ⟨l, hc⟩ rfl
      exact liftTurn hM χ hm2 hst hP hs hL hF hW hi.symm hc h'
    · haveI : Subsingleton B := ⟨fun a b => by
        by_contra hab
        exact h1 (by by_cases ha : a = l; exacts [⟨b, fun hb => hab (ha.trans hb.symm)⟩, ⟨a, ha⟩])⟩
      exact rankOneTurn hM χ hm2 hst l

theorem loops_exist_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (l : B) : ∃ γ, IsLoop cs χ st m l γ := turnInduction _ cs hM χ m hm2 st hst l rfl
end Final

end MilnorFibres.LoopProjection
