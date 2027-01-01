/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OrthEm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma A.6

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

Since $c_0\omega_i=s_i\omega_i=\gamma\omega_i=\omega_i-\alpha_i$, we have
\begin{equation}
\ip{\omega_i}{d_x}
=-\ip{\alpha_i}{\gamma l_x}
=\ip{\alpha_i}{d_x}-\ip{\alpha_i}{l_x},
\qquad
\ip{\omega_i}{c_0d_x}=\ip{\gamma\omega_i}{d_x}=-\bk ax .
\end{equation}
This proves (1). Match $c_0d_x=c_0'd'_{x'}$ blockwise in $V'$. The middle blocks list $(-1)^j$ times the positive roots once, restricting in $V'$ to exactly the parabolic lists. The end blocks list $-\alpha_{i'}$ for $i'\in I_0$ and $(-1)^m\alpha_k$ for $k\in I_1$, respectively, so only $i$ drops out. This gives (2).

Now $s_il_x=l_x$ and $\gamma'\omega_i=\omega_i$, so
\[
(1-\gamma')\pr_{V'}l_x=(1-\gamma')l_x=s_id_x=d'_{x'} .
\]
Invertibility on $V'$ gives the projection formula and hence $\bk{x'}{y'}=\ip{s_id_x}{l_y}=\bk xy$. Different components give zero brackets both ways. Within a component any reversal occurs inside one block, forcing both brackets to vanish by (A.3), as do ties for distinct labels. Thus compatibility and the order of pairs with a nonzero bracket are preserved.

Consequently complements correspond in order, since distinct complements are incompatible. Extend the correspondence to lifts by commuting with shifts, so the next complement corresponds also across the window boundary. Put
\[
L(v)=s_i\bigl(v-\ip{\gamma\omega_i}v\gamma\alpha_i\bigr).
\]
For matched window lifts (A.10) gives
\[
Ld_x=d'_{x'},\qquad
Ld_{\sh x}=(-1)^ms_i\gamma s_id_x=d'_{\sh x'},\qquad
Ld_{\sh a}=0 .
\]
Apply $L$ to (A.4) starting with $b$ in the window, so only $\sh a$ can represent $a$ internally. Each remaining $e$ with $c_e>0$ shares the original or shifted window with at least one endpoint and has nonzero bracket with each by (A.6). Hence $e'$ belongs to their component and remains strictly between them by the order rule in each shared window. Independence gives (4).

Finally the facets through $v_i$ are $[C,u]$ with $a\in C$, $u\in W'$. Projection takes their other vertices to $[x';ul'_{x'}]$, giving every parabolic facet equivariantly. It is injective since the discarded component of $ul_x$ along $\omega_i$ depends only on $x$. This proves (5).

The same proof step by step, with the names of the Lean lemmas:

(1) `c₁` fixes `ω_i` and `c₀ ω_i = ω_i - α_i`, so `⟨ω_i, c₀ d_x⟩ = ⟨γ ω_i, d_x⟩ = -⟨a|x⟩`. In the window that starts at `a` a label is compatible with `a` if and only if its bracket with `a` is `0` (`weight_test`).
(2) The bijection is given by its inverse `κ_c : x' ↦ x`; it carries the label `(β, k)` of `W_c` to the label `(β, k)` of `W`. Block by block the vectors `c₀ d_x` are, up to the sign of the block, the positive roots, and those of `V'` are the lists of the components (`labels`, `colour_part`, `signed_match`, `root_part`). So `d'_{x'} = s_i d_x` (`reflected`). The first and the last block are checked directly (`ends`).
(3) `s_i l_x = l_x` and `γ' ω_i = ω_i` give `l_x = l'_{x'} + τ ω_i`, that is, the projection formula, and `⟨x'|y'⟩ = ⟨x|y⟩` (fields `lv`, `bk` of `labels`). Brackets of different components are `0` (`cross_zero`). In a component a reversal of the order is inside one block; the sign rule for the two groups then makes both brackets `0`, so the order of pairs with a bracket different from `0` is kept (`ordered_base`, for all lifts `ordered`).
(4) Two different complements are not compatible, so the complements correspond in order, also over the boundary of the window (`walls`, `clusters`). If `c_e > 0`, then `e` has brackets different from `0` with both ends (`active_brackets`), so `e'` is strictly between them (`ordered`). The linear map `L` along the line of `c₀ d_(sh a)` carries the vectors of the two windows to the vectors of the component (`shifted_signed`, `last_direction`, `shifted_match`, `two_windows`). Applied to the relation (`read_wall`, `transport`) and with the independence of the vectors of a cluster (`coordinate`) it gives the same `c_e`, and `0` in the other components (`coefficients`).
(5) The facets that contain `v_i` are the `[C, u]` with `a ∈ C`, `u ∈ W'`; the projection of the other vertices gives each facet of the complex of `W'` once, and it commutes with `W'` (`facets`).
FROM THE LIBRARY: `labels`, `clusters`, `facets`, `walls` are the general statements on the star of a vertex, for both colours of `i`; their proofs are the block, sign and projection arguments of (2), (3), (5). The clauses `ST1`, `DV`, `BKX`, `BLK`, `NEXT` are proved in this module.
DIFFERENCE TO THE PROOF AS PRINTED: `L` is applied in dual form: the coordinates of the window basis `c₀ d_x` that vanish on `c₀ d_(sh a)` are applied to the relation, in place of `L` itself. For a node of the other colour the same step has the direction `α_i`.

FIDELITY STATEMENT

The statement of the paper:

\begin{enumerate}
\item $x$ is compatible with $a$ if and only if $c_0d_x\in V'$.
\item There is a bijection $x\mapsto x'$ from the $m$-labels compatible with $a$ to the disjoint union of the $m$-labels of the $W_c$ such that $d'_{x'}=s_id_x$ and $x'$ is in the block with the same number. It maps $(0,i')$ to $(0,i')$.
\item $l'_{x'}=\pr_{V'}l_x$ and $\bk{x'}{y'}=\bk xy$. The labels $x,y$ are compatible if and only if $x',y'$ are, where labels of different components are compatible.
\item Let $C\ni a$ be an $m$-cluster, $b\in C$, $b\ne a$, and let $b_1$ be the next complement of $b$. Then $b_1'$ is the next complement of $b'$ in $(C\setminus\{a\})'$, with the same $c_e$ for $e\ne a$, and $c_e=0$ if $e'$ and $b'$ are in different components.
\item $[x;y]\mapsto[x';\pr_{V'}y]$ is a $W'$-equivariant isomorphism from the link of $v_i$ onto the complex of $W'$.
\end{enumerate}

The Lean statement:

The colour `false` is `I_0`; `P c` are the node sets of the components of the diagram without `i`; `em` is the inclusion of the span of their simple roots; `W` is any finite irreducible Coxeter group, `m ≥ 1` (print: `m ≥ 2`).
(1) is `ST1`. (2): the bijection is given by its inverse `κ_c`, one to one on labels (`LABELS.inj`, `LABELS.dis`), onto the labels compatible with `a` (`LABELS.sur`); `DV` is `d'_{x'} = s_i d_x`; the blocks are `LABELS.bl` and `BLK`, with `(0,i') ↦ (0,i')`. (3): `LABELS.lv` (`l_x = l'_{x'} + τ ω_i`), `LABELS.bk`, `BKX`, `LABELS.cp`, `LABELS.cr`.
(4) is `NEXT`: from a next step in the component `c` with the numbers `c_e` to the next step in `W` with the same numbers, and `0` at the other components. Each cluster with `a` is `CStar C'` for exactly one family `C'` (`CLUSTERS`), and each label has exactly one next complement, so this is the statement of the paper. `WALLS` is the same for facets.
(5) is `FACETS`: the facets with `v_i` are the joins of facets of the components, by the vertex map `[x'; y'] ↦ [κ x'; y' + τ ω_i]`, the inverse of the map of the paper; its last clause is the equivariance. `ST1`, `DV`, `BKX` are for `i ∈ I_0`, as in the lemma; the other clauses hold for both colours. No theorem is cited.
-/
namespace MilnorFibres.WindowStars

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC LINKM
open TUBE (Vx Over WallF WallC)
open FUSSLINK (em pcs pchi Comps)
open PLZ5 (ST1 DV BKX BLK NEXT)
attribute [local instance] FUSSLINK.setFin

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

section
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M

variable (hst : ∀ j, ρ cs (Fw χ χ.order) (simpleRoot j) = -simpleRoot (st j))
  {i : B}

include hM hm hst in
private theorem weight_test (hi : χ.colour i = false) : ST1 cs χ st m i := by
  intro x hx h0 h1 hn
  have ha : IsPl χ (0, i) := by simp [IsPl, hi]
  have hfix : ρ cs (χ.prod true) (ω i) = ω i := by
    ext j
    rw [F59.OppAux.prod_coeff, ← ip_gf, ip_om hM χ]
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]
  have eq : ip M (ω i) (ρ cs (χ.prod false) (dv χ x)) = -bk χ (0, i) x := by
    rw [ip_symm, ← ip_rho cs (χ.prod false), col_sq, ← e3 hM χ ha hx,
      LINKM.lv0, rho_mul, hfix]
  have ne : (0, i) ≠ x := by
    intro e
    subst x
    exact hn (SL_refl χ _)
  have := L_pos hM χ (m := m)
  rw [eq, neg_eq_zero]
  exact Cp_win hM χ hm hst (s := 0) ha hx (by dsimp only; omega)
    (by omega) ne h0

section Matching
variable {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order)
    (simpleRoot j) = -simpleRoot (s' c j))

local notation "κκ" => kap χ st m i P s'

include hP in
private theorem colour_part (c : Fin r) (b : Bool) (v : P c →₀ ℝ) :
    ρ cs (χ.prod b) (em (P c) v) =
      em (P c) (ρ (pcs cs (P c)) ((pchi χ (P c)).prod b) v) -
        (if χ.colour i = b then ip M (simpleRoot i) (em (P c) v) else 0) • simpleRoot i := by
  ext j
  rw [F59.OppAux.prod_coeff, Finsupp.sub_apply]
  by_cases hj : j ∈ P c
  · have hij : i ≠ j := fun e => ni hP c (e.symm ▸ hj)
    rw [show ∀ u, em (P c) u j = u ⟨j, hj⟩ from fun u => FUSSLINK.em_at u ⟨j, hj⟩,
      show ∀ u, em (P c) u j = u ⟨j, hj⟩ from fun u => FUSSLINK.em_at u ⟨j, hj⟩,
      F59.OppAux.prod_coeff, ← FUSSLINK.em_form, FUSSLINK.em_simple]
    have zero (a : ℝ) : (a • simpleRoot i : V) j = 0 := by
      simp [simpleRoot, Finsupp.single_apply, hij]
    rw [zero, sub_zero] <;> rfl
  · rw [FUSSLINK.em_off _ hj, FUSSLINK.em_off _ hj]
    by_cases hji : j = i
    · subst j
      rw [Finsupp.smul_apply, smul_eq_mul, show (simpleRoot i : V) i = 1 by simp [simpleRoot]]
      split_ifs <;> simp [ip_gf]
    · obtain ⟨d, hd⟩ := (hP.cover j).1 (by simpa using hji)
      rw [hP.orth_simple (fun e : d = c => hj (e ▸ hd)) hd]
      rw [Finsupp.smul_apply, smul_eq_mul, show (simpleRoot i : V) j = 0 by simp [simpleRoot, Finsupp.single_apply, Ne.symm hji], mul_zero]
      simp

include hM hm hP hs in
private theorem signed_match (c : Fin r) {x : ℤ × P c} (hx : IsPl (pchi χ (P c)) x)
    (h0 : 0 ≤ x.1) (h1 : x.1 ≤ Lp (pchi χ (P c)) m - 1) :
    ρ cs (χ.prod false) (dv χ (κκ c x)) =
      em (P c) (ρ (pcs cs (P c)) ((pchi χ (P c)).prod false) (dv (pchi χ (P c)) x)) := by
  obtain ⟨a, _, hx', hy, _⟩ := win_lab hM χ hm hP hs (st := st) c hx h0 h1
  rw [dv_lab hM χ hm hy, dv_lab (hP.irr c) _ hm hx', eps_lft, FUSSLINK.em_smul] <;> rfl

include hM hm hP hs in
private theorem root_part (c : Fin r) {x : ℤ × P c} (hx : IsPl (pchi χ (P c)) x)
    (h0 : 0 ≤ x.1) (h1 : x.1 ≤ Lp (pchi χ (P c)) m - 1) :
    dv χ (κκ c x) = em (P c) (dv (pchi χ (P c)) x) -
      (if χ.colour i = false then ip M (simpleRoot i)
        (ρ cs (χ.prod false) (dv χ (κκ c x))) else 0) • simpleRoot i := by
  have e := signed_match hM χ hm (st := st) hP hs c hx h0 h1
  have f := congrArg (ρ cs (χ.prod false)) e
  rw [col_sq, colour_part χ hP, col_sq, ← e] at f
  exact f

include hM hm hP hs in
private theorem reflected (hi : χ.colour i = false) : DV cs χ m i P (kap χ st m i P s') := by
  intro c x hx h0 h1
  have e := root_part hM χ hm (st := st) hP hs c hx h0 h1
  rw [if_pos hi, ← ip_rho cs (χ.prod false), col_sq, ck_false χ hi,
    map_neg, LinearMap.neg_apply, neg_smul, sub_neg_eq_add] at e
  rw [rho_simple]
  exact (eq_sub_iff_add_eq).2 e.symm

include hM hm hst hP hs in
private theorem cross_zero (hi : χ.colour i = false) : BKX cs χ m P κκ := by
  intro c d x z hcd hx hz h0 h1 h2 h3
  have hL := labels hM χ hm hst hP hs
  obtain ⟨w0, w1, proj⟩ := hL.lv d z hz h2 h3
  have cp := (hL.sur _ (hL.pl d z hz) (kap_va hM χ hm hst hP hs d z hz)).2
    ⟨d, z, hz, rfl⟩
  rw [show va χ i = (0, i) by simp [va, hi]] at cp
  have ha : IsPl χ (0, i) := by simp [IsPl, hi]
  have hb := Cp_symm hM χ hm hst ha (hL.pl d z hz) cp (κκ d z) (0, i)
    (SL_refl χ (κκ d z)) (SL_refl χ (0, i)) (by simpa using w0) (by simpa using w1)
  unfold bk at hb ⊢
  rw [LINKM.dv0] at hb
  rw [← ip_rho cs (cs.simple i), ← reflected hM χ hm (st := st) hP hs hi c x hx h0 h1,
    rho_simple, hb, zero_smul, sub_zero, proj, map_add, map_smul, ip_x_om hM χ,
    FUSSLINK.em_off _ (ni hP c), smul_zero, add_zero, ip_gf, hP.orth hcd, mul_zero]

include hM hm hst hP hs in
private theorem ends : BLK cs χ m P κκ := by
  rintro c ⟨t, j⟩ hx
  constructor
  · intro ht
    change t = 0 at ht
    subst t
    have hj : χ.colour j = false := hx
    exact (labels hM χ hm hst hP hs).b0 c j hj 0 (Nat.zero_le _)
  · intro ht
    have hl := L_pos (hP.irr c) (pchi χ (P c)) (m := m)
    have h0 : 0 ≤ t := by dsimp only at ht; omega
    have hb := kap_bl hM χ hm hP hs (st := st) c hx h0 ht.le
    unfold Lp at ht ⊢
    rcases hb with ⟨e, _⟩ | ⟨_, e⟩ | ⟨n, _, hn, ⟨_, e⟩, _⟩
    · have : (0 : ℤ) ≤ (m : ℤ) * (pchi χ (P c)).order := by positivity
      omega
    · omega
    · have := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ m by omega)
        (show (0 : ℤ) ≤ (pchi χ (P c)).order by positivity)
      omega

-- Positive reverse brackets rule out both ties and reversals.
include hM hm hst hP hs in
private theorem ordered_base (c : Fin r) {x z : ℤ × P c}
    (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z)
    (h0 : 0 ≤ x.1) (h1 : z.1 ≤ Lp (pchi χ (P c)) m - 1)
    (hlt : x.1 < z.1) (hp : 0 < bk (pchi χ (P c)) z x) :
    (κκ c x).1 < (κκ c z).1 := by
  have hL := labels hM χ hm hst hP hs
  have px := hL.pl c x hx
  have pz := hL.pl c z hz
  rw [← hL.bk c z x hz hx (by omega) h1 h0 (by omega)] at hp
  rcases lt_trichotomy (κκ c x).1 (κκ c z).1 with h | h | h
  · exact h
  · have hn : κκ c z ≠ κκ c x := by
      intro e
      have hsx := hL.inj c z x hz hx (by rw [e]; exact SL_refl χ _)
      have eq := SL_win (hP.irr c) _ hsx (by omega) (by omega)
      exact hlt.ne (congrArg Prod.fst eq.symm)
    rw [e1 hM χ (x := κκ c x) (y := κκ c z) h, if_neg hn] at hp
    exact (lt_irrefl _ hp).elim
  · have wx := (hL.lv c x hx h0 (by omega)).2.1
    have wz := (hL.lv c z hz (by omega) h1).1
    have dx := kap_bl hM χ hm hP hs (st := st) c hx h0 (by omega)
    have dz := kap_bl hM χ hm hP hs (st := st) c hz (by omega) h1
    have small : (κκ c x).1 - (κκ c z).1 ≤ χ.order + 1 := by
      unfold Lp at h1 wx
      rcases dx with ⟨_, t⟩ | ⟨t, _⟩ | ⟨n, _, _, ⟨a, _⟩, _, b⟩
      · omega
      · omega
      rcases dz with ⟨t, _⟩ | ⟨_, t⟩ | ⟨l, _, _, ⟨_, u⟩, v, _⟩
      · omega
      · omega
      have hn := blk_lt (by omega) a u hlt.le
      have hl := blk_lt (by omega) v b h.le
      obtain rfl : n = l := le_antisymm hn hl
      rw [sub_mul, one_mul] at v
      omega
    exact (not_lt_of_ge (bk_np hM χ pz px (by omega) small) hp).elim

include hM hst in
private theorem second_window {x : ℤ × B} (hx : IsPl χ x)
    (h0 : LL ≤ x.1) (h1 : x.1 < LL + LL) :
    ∃ y, IsPl χ y ∧ 0 ≤ y.1 ∧ y.1 ≤ LL - 1 ∧ x = shk χ st m 1 y := by
  refine ⟨shk χ st m (-1) x, sh_pl' hM χ hst hx _, ?_, ?_, ?_⟩
  · rw [sh_fst', neg_one_mul]; omega
  · rw [sh_fst', neg_one_mul]; omega
  · rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']

include hM hm hst hP hs in
private theorem ordered (c : Fin r) {x z : ℤ × P c}
    (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z)
    (hlt : x.1 < z.1) (hgap : z.1 < x.1 + Lp (pchi χ (P c)) m)
    (hp : 0 < bk (pchi χ (P c)) z x) : (κκ c x).1 < (κκ c z).1 := by
  have hL := labels hM χ hm hst hP hs
  obtain ⟨k, h0, h1⟩ := win_ex (hP.irr c) (pchi χ (P c)) (m := m) (st := s' c) 0 x
  have px := sh_pl' (hP.irr c) _ (hs c) (m := m) hx k
  have pz := sh_pl' (hP.irr c) _ (hs c) (m := m) hz k
  have lt : (shk (pchi χ (P c)) (s' c) m k x).1 <
      (shk (pchi χ (P c)) (s' c) m k z).1 := by rw [sh_fst', sh_fst']; omega
  have key : (κκ c (shk (pchi χ (P c)) (s' c) m k x)).1 <
      (κκ c (shk (pchi χ (P c)) (s' c) m k z)).1 := by
    rcases lt_or_ge (shk (pchi χ (P c)) (s' c) m k z).1 (Lp (pchi χ (P c)) m) with l | l
    · exact ordered_base hM χ hm hst hP hs c px pz h0 (by omega) lt
        (by rw [bk_sh (hP.irr c) _ hm (hs c)]; exact hp)
    · obtain ⟨y, py, y0, y1, eq⟩ := second_window (hP.irr c) _ (hs c) pz l
        (by rw [sh_fst'] at h1 ⊢; omega)
      have a := (hL.lv c _ px h0 (by omega)).2.1
      have b := (hL.lv c y py y0 y1).1
      rw [eq, hL.sh c y py, sh_fst', one_mul]
      omega
  rw [hL.sh c x hx, hL.sh c z hz, sh_fst', sh_fst'] at key
  omega
end Matching

section Coefficients
variable {C D : Set (ℤ × B)} {b q : ℤ × B} {u : ℤ × B → ℝ}

include hM hm in
private theorem active_brackets (h : WallC χ st m C D b q u)
    {e : ℤ × B} (he : e ∈ Wn χ m (Rem χ st m C b) b.1) (hne : u e ≠ 0) :
    0 < bk χ e b ∧ 0 < bk χ q e := by
  have hi := h.nx.hi
  have hL := LL_ge hM χ hm
  have re := ((mem_Wn χ).1 he).1
  have pe := h.clu.1.pl _ re.1
  obtain ⟨be, eq⟩ := h.bt e he hne
  have pos : 0 < u e := lt_of_le_of_ne (h.nn e re) (Ne.symm hne)
  have one : bk χ e e = 1 := by rw [e1 hM χ (x := e) (y := e) rfl, if_pos rfl]
  have nn : ∀ f ∈ Wn χ m (Rem χ st m C b) b.1,
      0 ≤ u f * bk χ e f ∧ 0 ≤ u f * bk χ f e := by
    intro f hf
    by_cases hn : u f = 0
    · simp [hn]
    have rf := ((mem_Wn χ).1 hf).1
    have pf := h.clu.1.pl _ rf.1
    obtain ⟨bf, fq⟩ := h.bt f hf hn
    constructor
    · apply mul_nonneg (h.nn f rf)
      rcases le_or_gt f.1 e.1 with l | l
      · exact bk_ge hM χ pe pf (by omega) (by omega)
      · exact le_of_eq (cp0 hM χ h.clu.1 rf.1 re.1
          (fun a => by rw [a] at l; omega) (by omega) (by omega)).symm
    · apply mul_nonneg (h.nn f rf)
      rcases le_or_gt e.1 f.1 with l | l
      · exact bk_ge hM χ pf pe (by omega) (by omega)
      · exact le_of_eq (cp0 hM χ h.clu.1 re.1 rf.1
          (fun a => by rw [a] at l; omega) (by omega) (by omega)).symm
  have eb : bk χ b e = 0 := cp0 hM χ h.clu.1 re.1 h.mem
    (fun a => be.ne (congrArg Prod.fst a.symm)) (by omega) (by omega)
  have qe : bk χ e q = 0 := cp0 hM χ h.nx.cl'.1 (mem_add χ q) (Or.inl re)
    (fun a => eq.ne (congrArg Prod.fst a.symm)) (by omega) (by omega)
  constructor
  · have a : bk χ e b + bk χ e q =
        ∑ f ∈ Wn χ m (Rem χ st m C b) b.1, u f * bk χ e f := by
      unfold bk
      rw [← map_add, h.lr, map_sum]
      exact Finset.sum_congr rfl fun f _ => by rw [map_smul, smul_eq_mul]
    rw [qe, add_zero] at a
    rw [a]
    exact Finset.sum_pos' (fun f hf => (nn f hf).1) ⟨e, he, by rwa [one, mul_one]⟩
  · have a : bk χ b e + bk χ q e =
        ∑ f ∈ Wn χ m (Rem χ st m C b) b.1, u f * bk χ f e := by
      unfold bk
      rw [← LinearMap.add_apply, ← map_add, h.dr, ip_sum' χ]
    rw [eb, zero_add] at a
    rw [a]
    exact Finset.sum_pos' (fun f hf => (nn f hf).2) ⟨e, he, by rwa [one, mul_one]⟩

-- A coordinate only has to be tested on the support of the relation.
include hM hst in
private theorem read_wall (h : WallC χ st m C D b q u) {x : ℤ × B}
    (hx : x ∈ Rem χ st m C b) (φ : V →ₗ[ℝ] ℝ)
    (test : ∀ e ∈ Wn χ m (Rem χ st m C b) b.1, u e ≠ 0 →
      φ (dv χ e) = if SL χ st m x e then 1 else 0) :
    φ (dv χ b + dv χ q) = u x := by
  have hN := rem_pc hM χ hst h.clu.1 b
  obtain ⟨k, wk⟩ := win_ex hM χ (st := st) (m := m) b.1 x
  have hk : shk χ st m k x ∈ Wn χ m (Rem χ st m C b) b.1 :=
    (mem_Wn χ).2 ⟨hN.sh x hx k, wk⟩
  rw [h.dr, map_sum, Finset.sum_eq_single_of_mem _ hk]
  · have hu := TUBE.lab_all hM χ hst hN h.sh hx k
    by_cases hn : u (shk χ st m k x) = 0
    · rw [hn, zero_smul, map_zero, ← hu, hn]
    · rw [map_smul, test _ hk hn, if_pos (show SL χ st m x (shk χ st m k x) from ⟨k, rfl⟩),
        hu, smul_eq_mul, mul_one]
  · intro e he ne
    by_cases hn : u e = 0
    · rw [hn, zero_smul, map_zero]
    have off : ¬ SL χ st m x e := fun he' =>
      ne (win_ne hM χ ((mem_Wn χ).1 he).2 wk
        (SL_trans hM χ hst (SL_symm hM χ hst he') ⟨k, rfl⟩))
    rw [map_smul, test e he hn, if_neg off, smul_zero]

include hM hm hst in
private theorem coordinate (h : WallC χ st m C D b q u)
    {x : ℤ × B} (hx : x ∈ Rem χ st m C b) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ (dv χ b + dv χ q) = u x ∧
      ∀ e ∈ Wn χ m C b.1, φ (dv χ e) = if SL χ st m x e then 1 else 0 := by
  obtain ⟨k, wk⟩ := win_ex hM χ (st := st) (m := m) b.1 x
  have hk : shk χ st m k x ∈ Wn χ m C b.1 := (mem_Wn χ).2 ⟨h.clu.1.sh x hx.1 k, wk⟩
  have hi := d_li hM χ (Wn_Cmp hM χ h.clu.1 b.1)
  haveI : Nonempty (Wn χ m C b.1) := ⟨⟨_, hk⟩⟩
  let bs := basisOfLinearIndependentOfCardEqFinrank hi
    (by simp [cl_card hM χ hm hst h.clu b.1])
  have rep : ∀ z : Wn χ m C b.1, bs z = dv χ (z : ℤ × B) := fun z => by simp [bs]
  let φ := bs.coord ⟨_, hk⟩
  have test : ∀ e ∈ Wn χ m C b.1, φ (dv χ e) = if SL χ st m x e then 1 else 0 := by
    intro e he
    by_cases sl : SL χ st m x e
    · have eq := win_ne hM χ ((mem_Wn χ).1 he).2 wk
        (SL_trans hM χ hst (SL_symm hM χ hst sl) ⟨k, rfl⟩)
      rw [if_pos sl, eq, ← rep ⟨_, hk⟩]
      unfold φ
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    · have ne : (⟨e, he⟩ : Wn χ m C b.1) ≠ ⟨_, hk⟩ :=
        fun f => sl ⟨k, congrArg Subtype.val f⟩
      rw [if_neg sl, ← rep ⟨e, he⟩]
      unfold φ
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne' ne]
  refine ⟨φ, read_wall hM χ hst h hx φ ?_, test⟩
  intro e he _
  obtain ⟨re, we⟩ := (mem_Wn χ).1 he
  exact test e ((mem_Wn χ).2 ⟨re.1, we⟩)
end Coefficients

-- Normalize lifts by the same shift on both sides of the correspondence.
private noncomputable def shiftMap (m : ℕ) (k : ℤ) : V →ₗ[ℝ] V :=
  sg ((m : ℤ) * k) • (ρ cs (gg ^ k))

include hM hst in
private theorem shift_root (m : ℕ) (k : ℤ) (x : ℤ × B) :
    shiftMap χ m k (dv χ x) = dv χ (shk χ st m k x) := by
  rw [dv_sh hM χ hst, sgv_sg] <;> rfl

include hM hst in
private theorem shifted_signed (m : ℕ) (x : ℤ × B) :
    ρ cs (χ.prod false) (dv χ (shk χ st m 1 x)) =
      sg (m : ℤ) • ρ cs (χ.prod true) (dv χ x) := by
  rw [dv_sh hM χ hst, mul_one, zpow_one, sgv_sg, map_smul, ck_gg]

private theorem last_direction (i : B) (hi : χ.colour i = true) :
    ρ cs (χ.prod true) (dv χ (va χ i)) = simpleRoot i := by
  have f : Fw χ (-1) = gg⁻¹ * χ.prod false := by
    unfold Fw
    rw [show (-1 : ℤ) / 2 = -1 by omega, if_neg (show (-1 : ℤ) % 2 ≠ 0 by omega),
      zpow_neg_one]
  rw [show va χ i = (-1, i) by simp [va, hi], ← ck_gg χ]
  change ρ cs (χ.prod false) (ρ cs gg (ρ cs (Fw χ (-1)) (simpleRoot i))) = _
  rw [f, rho_mul cs gg⁻¹, rho_inv', col_sq]

section Transfer
variable {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order)
    (simpleRoot j) = -simpleRoot (s' c j))

local notation "κκ" => kap χ st m i P s'

-- After a shift the discrepancy is exactly in the direction killed by L.
include hM hm hst hP hs in
private theorem shifted_match (c : Fin r) {y : ℤ × P c} (hy : IsPl (pchi χ (P c)) y)
    (h0 : 0 ≤ y.1) (h1 : y.1 ≤ Lp (pchi χ (P c)) m - 1) :
    ∃ t : ℝ, ρ cs (χ.prod false) (dv χ (shk χ st m 1 (κκ c y))) =
      em (P c) (ρ (pcs cs (P c)) ((pchi χ (P c)).prod false)
        (dv (pchi χ (P c)) (shk (pchi χ (P c)) (s' c) m 1 y))) -
      t • ρ cs (χ.prod false) (dv χ (shk χ st m 1 (va χ i))) := by
  have diff : ∃ t : ℝ, ρ cs (χ.prod true) (dv χ (κκ c y)) =
      em (P c) (ρ (pcs cs (P c)) ((pchi χ (P c)).prod true) (dv (pchi χ (P c)) y)) -
        t • ρ cs (χ.prod true) (dv χ (va χ i)) := by
    have r0 := root_part hM χ hm (st := st) hP hs c hy h0 h1
    cases hi : χ.colour i
    · rw [if_pos hi] at r0
      refine ⟨ip M (simpleRoot i) (ρ cs (χ.prod false) (dv χ (κκ c y))), ?_⟩
      rw [show va χ i = (0, i) by simp [va, hi], LINKM.dv0]
      conv_lhs => rw [r0, map_sub, map_smul, colour_part χ hP]
      simp [hi]
    · simp [hi] at r0
      refine ⟨ip M (simpleRoot i) (em (P c) (dv (pchi χ (P c)) y)), ?_⟩
      rw [r0, colour_part χ hP, if_pos hi, last_direction χ i hi]
  obtain ⟨t, ht⟩ := diff
  refine ⟨t, ?_⟩
  rw [shifted_signed hM χ hst, shifted_signed (hP.irr c) _ (hs c),
    shifted_signed hM χ hst, FUSSLINK.em_smul, ht, smul_sub, smul_comm (sg (m : ℤ)) t]

include hM hm hst hP hs in
private theorem two_windows (c : Fin r) (ψ : V →ₗ[ℝ] ℝ)
    {x : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (h0 : 0 ≤ x.1)
    (h1 : x.1 < Lp (pchi χ (P c)) m + Lp (pchi χ (P c)) m)
    (kill : LL ≤ (κκ c x).1 →
      ψ (ρ cs (χ.prod false) (dv χ (shk χ st m 1 (va χ i)))) = 0) :
    ψ (ρ cs (χ.prod false) (dv χ (κκ c x))) =
      ψ (em (P c) (ρ (pcs cs (P c)) ((pchi χ (P c)).prod false) (dv (pchi χ (P c)) x))) := by
  rcases lt_or_ge x.1 (Lp (pchi χ (P c)) m) with h | h
  · rw [signed_match hM χ hm (st := st) hP hs c hx h0 (by omega)]
  · obtain ⟨y, hy, y0, y1, rfl⟩ := second_window (hP.irr c) _ (hs c) hx h h1
    have hL := labels hM χ hm hst hP hs
    have wy := (hL.lv c y hy y0 y1).1
    rw [hL.sh c y hy] at kill ⊢
    have hz := kill (by rw [sh_fst', one_mul]; omega)
    obtain ⟨t, ht⟩ := shifted_match hM χ hm hst hP hs c hy y0 y1
    rw [ht, map_sub, map_smul, hz, smul_zero, sub_zero]

-- Pull back a coordinate through L. A shifted term forces the shifted
-- distinguished place into the ambient window, even when its time is L-1.
include hM hm hst hP hs in
private theorem transport (c : Fin r) {b : ℤ × P c} (hb : IsPl (pchi χ (P c)) b)
    (φ : V →ₗ[ℝ] ℝ) (kill : ∀ a, SL χ st m (va χ i) a →
      (κκ c b).1 ≤ a.1 → a.1 ≤ (κκ c b).1 + LL - 1 → φ (dv χ a) = 0) :
    ∃ T : (P c →₀ ℝ) →ₗ[ℝ] ℝ, ∀ x, IsPl (pchi χ (P c)) x →
      b.1 ≤ x.1 → x.1 ≤ b.1 + Lp (pchi χ (P c)) m - 1 →
      (κκ c b).1 ≤ (κκ c x).1 → (κκ c x).1 ≤ (κκ c b).1 + LL - 1 →
      T (dv (pchi χ (P c)) x) = φ (dv χ (κκ c x)) := by
  have hL := labels hM χ hm hst hP hs
  obtain ⟨k, b0, b1⟩ := win_ex (hP.irr c) (pchi χ (P c)) (m := m) (st := s' c) 0 b
  have pb := sh_pl' (hP.irr c) _ (hs c) (m := m) hb k
  have wb := hL.lv c _ pb b0 (by omega)
  have lo := wb.1
  have hi := wb.2.1
  rw [hL.sh c b hb, sh_fst'] at lo hi
  rw [sh_fst'] at b0 b1
  let ψ := (φ.comp (shiftMap χ m (-k))).comp (ρ cs (χ.prod false))
  have back (y : ℤ × B) : ψ (ρ cs (χ.prod false) (dv χ y)) =
      φ (dv χ (shk χ st m (-k) y)) := by
    unfold ψ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, col_sq, shift_root hM χ hst]
  let inc : (P c →₀ ℝ) →ₗ[ℝ] V :=
    { toFun := em (P c)
      map_add' := fun u v => FUSSLINK.em_add u v
      map_smul' := fun t v => FUSSLINK.em_smul t v }
  refine ⟨((ψ.comp inc).comp (ρ (pcs cs (P c)) ((pchi χ (P c)).prod false))).comp
    (shiftMap (pchi χ (P c)) m k), ?_⟩
  intro x hx x0 x1 _ z1
  have px := sh_pl' (hP.irr c) _ (hs c) (m := m) hx k
  have hz : LL ≤ (κκ c (shk (pchi χ (P c)) (s' c) m k x)).1 →
      ψ (ρ cs (χ.prod false) (dv χ (shk χ st m 1 (va χ i)))) = 0 := by
    intro hh
    rw [hL.sh c x hx, sh_fst'] at hh
    rw [back]
    have vaTime : (va χ i).1 = 0 ∨ (va χ i).1 = -1 := by
      unfold va
      split <;> simp
    apply kill _ ⟨-k + 1, sh_sh' hM χ hst (-k) 1 (va χ i)⟩
    · rw [sh_fst', sh_fst', one_mul, neg_mul]; omega
    · rw [sh_fst', sh_fst', one_mul, neg_mul]; omega
  have eq := two_windows hM χ hm hst hP hs c ψ px
    (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) hz
  rw [hL.sh c x hx, back, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at eq
  rw [LinearMap.comp_apply, shift_root (hP.irr c) _ (hs c)]
  exact eq.symm

include hM hm hst hP hs in
private theorem coefficients : NEXT cs χ st m i P s' κκ := by
  intro C hC c D b q u h
  have hL := labels hM χ hm hst hP hs
  have hva := kap_va hM χ hm hst hP hs
  have hc := cs_cl hM χ hm hst hP hs hL hva hC
  have hb : κκ c b ∈ CStar χ st m i κκ C := Or.inr ⟨c, b, h.mem, rfl⟩
  have nx := nxt_kap hM χ hm hst hP hs hL hva hC c h.mem h.nx
  obtain ⟨v, hw⟩ := TUBE.wallC_ex hM χ hm hst hc hb nx
  refine ⟨v, ?_, ?_⟩
  · rw [h.eq, cs_upd hM χ hm hst hP hs hL hva hC c h.mem h.nx.pl' h.nx.cl']
    exact hw
  have Lc := LL_ge (hP.irr c) (pchi χ (P c)) hm
  have La := LL_ge hM χ hm
  have lo := h.nx.lo
  have hi := h.nx.hi
  have alo := nx.lo
  have ahi := nx.hi
  have compare (d : Fin r) (x : ℤ × P d) (px : IsPl (pchi χ (P d)) x)
      (rx : κκ d x ∈ Rem χ st m (CStar χ st m i κκ C) (κκ c b)) :
      ∃ T : (P c →₀ ℝ) →ₗ[ℝ] ℝ,
        T (dv (pchi χ (P c)) b + dv (pchi χ (P c)) q) = v (κκ d x) ∧
        ∀ e ∈ Wn (pchi χ (P c)) m (Rem (pchi χ (P c)) (s' c) m (C c) b) b.1,
          u e ≠ 0 → T (dv (pchi χ (P c)) e) =
            if SL χ st m (κκ d x) (κκ c e) then 1 else 0 := by
    obtain ⟨φ, val, test⟩ := coordinate hM χ hm hst hw rx
    have kill : ∀ a, SL χ st m (va χ i) a →
        (κκ c b).1 ≤ a.1 → a.1 ≤ (κκ c b).1 + LL - 1 → φ (dv χ a) = 0 := by
      intro a ha t0 t1
      have off : ¬ SL χ st m (κκ d x) a := fun sl =>
        hva d x px (SL_trans hM χ hst ha (SL_symm hM χ hst sl))
      rw [test a ((mem_Wn χ).2 ⟨Or.inl ha, t0, t1⟩), if_neg off]
    obtain ⟨T, trans⟩ := transport hM χ hm hst hP hs c h.nx.pl φ kill
    refine ⟨T, ?_, ?_⟩
    · rw [map_add, trans b h.nx.pl le_rfl (by omega) le_rfl (by omega),
        trans q h.nx.pl' (by omega) (by omega) (by omega) (by omega), ← map_add, val]
    · intro e he hn
      obtain ⟨re, t0, t1⟩ := (mem_Wn (pchi χ (P c))).1 he
      have pe := (hC c).1.pl e re.1
      obtain ⟨be, eq⟩ := h.bt e he hn
      obtain ⟨p, p'⟩ := active_brackets (hP.irr c) _ hm h he hn
      have l := ordered hM χ hm hst hP hs c h.nx.pl pe be (by omega) p
      have r' := ordered hM χ hm hst hP hs c pe h.nx.pl' eq (by omega) p'
      have w : κκ c e ∈ Wn χ m (CStar χ st m i κκ C) (κκ c b).1 :=
        (mem_Wn χ).2 ⟨Or.inr ⟨c, e, re.1, rfl⟩, l.le, by omega⟩
      rw [trans e pe t0 t1 l.le (by omega), test _ w]
  constructor
  · intro x hx
    have px := (hC c).1.pl x hx.1
    obtain ⟨T, val, test⟩ := compare c x px
      ⟨Or.inr ⟨c, x, hx.1, rfl⟩, fun h' => hx.2 (hL.inj c b x h.nx.pl px h')⟩
    rw [← val]
    apply read_wall (hP.irr c) _ (hs c) h hx T
    intro e he hn
    have pe := (hC c).1.pl e ((mem_Wn _).1 he).1.1
    rw [test e he hn, kap_SL hM χ hst hs hL c px pe]
  · intro d hd x hx
    have px := (hC d).1.pl x hx
    obtain ⟨T, val, test⟩ := compare d x px
      ⟨Or.inr ⟨d, x, hx, rfl⟩, hL.dis c d b x (Ne.symm hd) h.nx.pl px⟩
    rw [← val, h.dr, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have pe := (hC c).1.pl e ((mem_Wn _).1 he).1.1
    by_cases hn : u e = 0
    · rw [hn, zero_smul, map_zero]
    · rw [map_smul, test e he hn, if_neg (hL.dis d c x e hd px pe), smul_zero]
end Transfer
end

theorem star_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ j, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot j) = -simpleRoot (st j)) (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    ∃ κ τ, LABELS cs χ st m i P s' κ τ ∧ CLUSTERS cs χ st m i P s' κ ∧ FACETS cs χ st m i P s' κ τ ∧ WALLS cs χ st m i P s' κ τ ∧ NEXT cs χ st m i P s' κ ∧ BLK cs χ m P κ ∧
      (χ.colour i = false → ST1 cs χ st m i ∧ DV cs χ m i P κ ∧ BKX cs χ m P κ) := by
  have hL := labels hM χ hm hst hP hs
  have hva := kap_va hM χ hm hst hP hs
  refine ⟨_, _, hL, clusters hM χ hm hst hP hs hL hva, ?_, walls hM χ hm hst hP hs hL hva,
    coefficients hM χ hm hst hP hs, ends hM χ hm hst hP hs, ?_⟩
  · exact facets hM χ hm hst hP hs hL hva
  · intro hi
    exact ⟨weight_test hM χ hm hst hi, reflected hM χ hm (st := st) hP hs hi,
      cross_zero hM χ hm hst hP hs hi⟩

end MilnorFibres.WindowStars
