/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EdgeFacts
public import Library.MilnorSteps.OrdWord
public import Library.MilnorTools.PolyEqOfDeriv
public import Library.MilnorSteps.TurnCongr
public import Library.MilnorSteps.FlatYUniq

@[expose] public section

/-!
# Proposition 8.12

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

Let $P$ project orthogonally onto $U$ and put $a_J=g_J/\sqrt{\delta_J}$. For $j\in J$, (8.9) gives
\[
P\alpha'_j=d_jg_J/\delta_J,\qquad
\sum_{j\in J}\pi_{\alpha'_j}|_U=\pi_{a_J}.
\]
Thus $r_J|_U=1-2\pi_{a_J}$, giving a finite reflection group.

Points of $C=U\cap C'=\{x\in U:\ip{x}{a_J}>0\ \forall J\}$ have trivial $W'$-stabilisers. Indeed a shortest nonempty simple expression sends its last simple root negative. Otherwise some preceding letter changes its transported sign back, hence reflects in that transported root (only one simple coefficient changes), so conjugating across the intervening word cancels both letters. Thus restriction is faithful and $C$ is a chamber, its facets being mirrors.

Now $\ip{a_J}{a_L}=-\sqrt{M_{JL}M_{LJ}}$, giving the formula since the transverse chamber angle is $\pi/m_{JL}$ (the dihedral mirrors are equally spaced with none intervening). The diagram inherits connectedness and colouring. The bipartite Coxeter element upstairs restricts faithfully to that downstairs, giving $h=h'$.

Every restricted ambient mirror is a translate of a chamber wall: it misses every translate of $C$, and the closed translates cover $U$ since maximising pairing with a fixed point of $C$ on each orbit puts the maximiser in $\overline C$. Above wall $J$ lie exactly the simple mirrors indexed by $J$: by positivity of simple coefficients a positive root projecting along $a_J$ is supported in $J$, where reflecting one coefficient precludes mixed support.

Consequently grouping (3.1) upstairs by restricted mirrors gives on $U$ precisely the downstairs system, by conjugating the projection identity above. Symmetry makes $U^\perp$ invariant too, so projecting flat vectors restricts flat functions.

By Lemmas 3.1 and 3.2, $p'_j|_C$ is a positive multiple of $p_J$, since it vanishes on wall $J$. Matching colours therefore preserves real flat functions under restriction. Continue along downstairs regular paths and take limits in downstairs sectors, each contained in an upstairs sector by the mirror description. This proves the inclusion, and the assertion about restriction of forms follows immediately.

The same proof step by step, with the names of the Lean lemmas:

(Group.) The projection `P` to `U` sends `α'_j`, `j ∈ J`, to `d_j g_J/δ_J`, so the sum of the projections on the `α'_j` restricts to the projection on `a_J = g_J/√δ_J` and `r_J` acts on `U` as the reflection in `g_J`. Points of
`C = U ∩ C'` have trivial stabiliser in `W'`, so `C` is a chamber of the group `W` of the `r_J`, with the walls `a_J^⊥`. The Gram numbers `⟨a_J, a_L⟩ = -√(M_JL M_LJ)` and the angle `π/m_JL` give the bonds. The bipartite Coxeter element of `W'`
restricts faithfully to the one of `W`, so `h = h'`. Each upstairs mirror meets `U` in a mirror of `W`, and conversely (`reg_io`, `reg_of_io`).
(Flat functions.) Grouped by the restricted mirrors the system of `W'` is on `U` the system of `W` (`Lam_io`), so flat functions restrict to flat functions (`sol_io`). By Lemmas 3.1 and 3.2 the restriction of `p'_j` to `C` vanishes on the wall `J`,
so it is a multiple of `p_J`, and the factor is positive because both are positive on `C` (`wall_io`). Colours match, so real flat functions restrict to real flat functions on `C`, and by continuation along regular paths of `U_ℂ` everywhere (`real_io`).
(Limits.) For `x ∈ Σ(W)` take a convex regular set upstairs with `x` in its closure that contains regular points of `U_ℂ` near `x`; it meets `U_ℂ` in such a set for `W`. A real flat function upstairs has a limit at `x`, and this is the limit of its
restriction, which is real (`sig_io`). The claim on forms follows.
FROM THE LIBRARY. For the group part the general lemmas on folded root systems (`fold_u`, `block_lift`, `fold_group` and the lemmas before them): the cancellation in a shortest expression gives the trivial stabilisers and `C = U ∩ C'` (`exch`, `refl_conj`, `refl_pos`, `eq_one_of_pos`, `eq_one_of_fix`, `chamber_iff`), the maximal pairing with a point of `C` on each orbit gives the cover by the closed translates (`exists_move`),
and the positivity of the simple coefficients gives the mirrors over a wall (`line_pos`, `line_sum`). In this file: the order of a word (`word_order`, `order_same`) and the angle (`wall_angle`). For the flat functions: `restrict_omega` for the grouping, `Z3Wall.lem_wall` (Lemma 3.2), `Z3Flat.sig_iff`, `rl_ex` (the condition of the definition of `Σ` does not depend on the sector).

FIDELITY STATEMENT

The statement of the paper:

The $r_J$ preserve $U$ and act on it as the reflections in the $g_J$. They generate on $U$ a finite reflection group $W$, whose diagram has the nodes $J\in\mathcal J$, where $J$ and $L$ are joined by a bond of order $m_{JL}$ with $4\cos^2(\pi/m_{JL})=M_{JL}M_{LJ}$. If $W$ is irreducible, then its Coxeter number is $h'$. For each level $m\geq2$ and for the induced colouring of $W$
\[
\Sig(W)\subset\Sig(W').
\]
So if $P'$ is a $W'$-invariant form of degree $mh'+2$ with $\Re P'>0$ on $\Sig(W')\setminus\{0\}$, then $P'|_{U_\C}$ is a $W$-invariant form of degree $mh+2$ with positive real part on $\Sig(W)\setminus\{0\}$.

The Lean statement:

`M L J'` is `M_{LJ}`; `cs'`, `cs` are `W'`, `W` as Coxeter groups with the simple roots `a` and `foldSimple a π d J` (the multiple of `g_J` of length `√2`); `IsGram` ties the matrices to the roots, and the bond clause gives the order `m_JL` as the order of the product.
`Sig` is `Σ` with sectors for the real structures `R'`, `R` (`IsRl`). The print supposes that `W` is irreducible for the Coxeter number only; clause 6 proves that it is. `m ≥ 1` (print: `m ≥ 2`). `IsForm ⊤ k P`: `P` is a homogeneous complex polynomial of degree `k` on
`E × E = E_ℂ`. No theorem is cited.
-/
noncomputable section
namespace MilnorFibres.Folding
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open SOLM (IsSolm)
open BOUNDM (BVm)
open HREALM (IsRealFormm sol_eqOn)
open ORTHM (IsEdgeBasism)
open OBEDGE (tube re2c oCh cCh)
open FOLDU SETCMP THMRED
open Z3Flat (Nice RLim RlOn Sig IsRl good_nice rl_ex sector_nice sig_iff nm_iff)
open scoped InnerProductSpace

section Edge
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- Lemma 3.2 for the edge basis: `p_j` is 0 on the wall `j` and positive on the chamber -/
theorem edge_facts (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) (j : B) :
    (∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → p j z = 0) ∧ ∀ x ∈ oCh M, (p j (re2c x)).im = 0 ∧ 0 < (p j (re2c x)).re := by
  obtain ⟨P, h1, h2, h3, h4, h5, -⟩ := Z3Wall.lem_wall hM χ hm hω
  obtain ⟨c, hc, hP⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closure (tube M), P j z = (c : ℂ) * p j z := by
    refine ⟨(P j (cv (ω j))).re, (h5 j).2, fun z hz => ?_⟩
    rw [BOUNDM.expand cs χ m hm hM hω hp.1 hp.2 (h1 j) z hz, Finset.sum_eq_single j]
    · congr 1; exact Complex.ext (by simp) (by simp [(h5 j).1])
    · intro i _ hi; rw [h4 j i hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨fun z hz h0 => ?_, fun x hx => ?_⟩
  · have := h3 j z hz h0
    rw [hP z hz] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 hc.ne')
  · obtain ⟨a, b⟩ := h2 j x hx
    rw [hP _ (subset_closure (tube_re hx))] at a b
    rw [Complex.im_ofReal_mul] at a; rw [Complex.re_ofReal_mul] at b
    exact ⟨(mul_eq_zero.1 a).resolve_left hc.ne', (pos_iff_pos_of_mul_pos b).1 hc⟩

/-- membership in the real structure depends only on the germ -/
theorem rl_congr {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) {e : Reg cs} {f g : (B → ℂ) → ℂ} (h : f =ᶠ[𝓝 (vc cs e.1)] g) (hf : f ∈ R e) : g ∈ R e := by
  obtain ⟨q, -, h2⟩ := hR.1 e
  have h3 := h2.self_of_nhds
  obtain ⟨c, hc⟩ := (h3 f).1 hf
  exact (h3 g).2 ⟨c, h.symm.trans hc⟩
end Edge

section Main
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {Φ : Set E} {a : I → E} {π : I → J} {d : I → ℝ} {N : J → J → ℝ}
  (hΦ : IsRootSystem Φ) (ha : IsSimpleSystem Φ a) (F : IsFolding a π d N)
  (H : RestrictHyp Φ a (foldSpace a π d) (foldRoots a π d) (foldSimple a π d) π)
  {MI : CoxeterMatrix I} {W' : Type} [Group W'] [Finite W'] {cs' : CoxeterSystem MI W'} (hMI : IsIrreducible MI) (hGI : IsGram MI a)
  {MJ : CoxeterMatrix J} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem MJ W} (hMJ : IsIrreducible MJ) (hGJ : IsGram MJ (foldSimple a π d))
  {χ' : Bicolouring cs'} {χ : Bicolouring cs} {m : ℕ}

/-- the inclusion `U_ℂ ⊆ V'_ℂ` in the coordinates at the simple roots -/
def io (π : I → J) (d : I → ℝ) : (J → ℂ) →L[ℂ] (I → ℂ) := ContinuousLinearMap.pi fun i => ((ray π d i : ℝ) : ℂ) • ContinuousLinearMap.proj (π i)
theorem io_apply (y : J → ℂ) (i : I) : io π d y i = ((ray π d i : ℝ) : ℂ) * y (π i) := rfl

include H hGJ in
theorem och_ex : ∃ x, x ∈ oCh MJ := by
  haveI : Nonempty J := ⟨π (Classical.arbitrary I)⟩
  obtain ⟨y, hy⟩ := H.h4_nonempty
  have hs := THMRED.span_top H.rootSystem H.h4_simple H.h3_irred
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show y ∈ Submodule.span ℝ (range (foldSimple a π d)) by rw [hs]; trivial)
  exact ⟨c, (mem_ch hGJ).1 (by rw [Tr_apply, hc]; exact hy)⟩

include hΦ ha F in
theorem Tr_io (x : J → ℝ) : Tr a (fun i => ray π d i * x (π i)) = (Tr (foldSimple a π d) x : foldSpace a π d) := by
  rw [Tr_apply, Tr_apply, Submodule.coe_sum, ← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_smul, simple_eq_sum hΦ ha F j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, smul_smul, mul_comm]

include hΦ ha F in
theorem TC_io (y : J → ℂ) : TC a (io π d y) = incl (TC (foldSimple a π d) y) := by
  rw [TC_apply, TC_apply]
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (Tr_io hΦ ha F fun j => (y j).re)
    exact congrArg (Tr a) (funext fun i => by rw [io_apply, Complex.re_ofReal_mul])
  · refine Eq.trans ?_ (Tr_io hΦ ha F fun j => (y j).im)
    exact congrArg (Tr a) (funext fun i => by rw [io_apply, Complex.im_ofReal_mul])

include hΦ ha F hGI hGJ in
/-- `α'_i` restricts to a positive multiple of `α_{[i]}` -/
theorem pr_io (i : I) (y : J → ℂ) : pr MI (simpleRoot i) (io π d y) = ((ray π d i : ℝ) : ℂ) * pr MJ (simpleRoot (π i)) y := by
  have h1 := cval_TC hGI (simpleRoot i) (io π d y)
  have h2 := cval_TC hGJ (simpleRoot (π i)) y
  rw [Tr_simple] at h1 h2
  rw [TC_io hΦ ha F, cval_incl, proj_a hΦ ha F, cval_smul, h2] at h1
  linear_combination -h1 / 2

include hΦ ha F hGI hGJ in
theorem tube_io {y : J → ℂ} (hy : y ∈ tube MJ) : io π d y ∈ tube MI := fun i => by
  rw [pr_io hΦ ha F hGI hGJ, Complex.re_ofReal_mul]; exact mul_pos (ray_pos F i) (hy _)

include hΦ ha F H hGI hGJ in
/-- Proposition 8.12 -/
theorem reg_io {y : J → ℂ} (hy : ∀ b ∈ roots cs, pr MJ b y ≠ 0) : ∀ b ∈ roots cs', pr MI b (io π d y) ≠ 0 := fun b hb h0 => by
  have h1 := cval_TC hGI b (io π d y)
  have hbΦ := root_mem (cs := cs') hGI hΦ ha hb
  rw [h0, mul_zero, TC_io hΦ ha F, cval_incl] at h1
  obtain ⟨r, hr, hbr⟩ := exists_line H hbΦ
  have h2 := proj_on_line (H.rootSystem.norm r hr.1) hbr
  rw [h2, cval_smul] at h1
  obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs) hGJ H.rootSystem H.h4_simple hr.1
  rw [cval_TC hGJ] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · refine H.h1_ne _ hbΦ ?_
    rw [h2, Complex.ofReal_eq_zero.1 h, zero_smul]
  · exact hy u hu ((mul_eq_zero.1 h).resolve_left two_ne_zero)

include hΦ ha F H hGI hGJ in
/-- each mirror of `W` is in an upstairs mirror -/
theorem reg_of_io {y : J → ℂ} (hy : ∀ b ∈ roots cs', pr MI b (io π d y) ≠ 0) : ∀ b ∈ roots cs, pr MJ b y ≠ 0 := fun b hb h0 => by
  have hr := root_mem (cs := cs) hGJ H.rootSystem H.h4_simple hb
  have hn := H.rootSystem.norm _ hr
  have hr0 : Tr (foldSimple a π d) b ≠ 0 := fun h => by rw [h, inner_zero_left] at hn; norm_num at hn
  obtain ⟨c, hc, hL⟩ : ∃ c ∈ Φ, (ℝ ∙ Tr (foldSimple a π d) b) = ℝ ∙ proj (foldSpace a π d) c := by
    have : (ℝ ∙ Tr (foldSimple a π d) b) ∈ {L : Submodule ℝ (foldSpace a π d) | ∃ b ∈ Φ, L = ℝ ∙ proj (foldSpace a π d) b} := by
      rw [H.h1_lines]; exact ⟨_, hr0, ((H.h1_roots _).1 hr).2, rfl⟩
    exact this
  obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs') hGI hΦ ha hc
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (show proj (foldSpace a π d) (Tr a u) ∈ ℝ ∙ Tr (foldSimple a π d) b by rw [hL]; exact Submodule.mem_span_singleton_self _)
  have h1 := cval_TC hGI u (io π d y)
  rw [TC_io hΦ ha F, cval_incl, ← ht, cval_smul, cval_TC hGJ, h0, mul_zero, mul_zero] at h1
  exact hy u hu ((mul_eq_zero.1 h1.symm).resolve_left two_ne_zero)

include hΦ ha F H hGI hGJ in
/-- Proposition 8.12 -/
theorem Lam_io (hsI : Submodule.span ℝ (range a) = ⊤) {y : J → ℂ} (hy : ∀ b ∈ roots cs, pr MJ b y ≠ 0) (ξ : J → ℂ) (l : (I → ℂ) →L[ℂ] ℂ) :
    (Lam cs' m (io π d y) (io π d ξ) l).comp (io π d) = Lam cs m y ξ (l.comp (io π d)) := by
  obtain ⟨P, hP, -⟩ := PLZ1S.P_ex ha.indep hsI
  have key : ∀ w : E × E, (Lw a w).comp (io π d) = Lw (foldSimple a π d) (projC _ w) := fun w => ContinuousLinearMap.ext fun η => by
    rw [ContinuousLinearMap.comp_apply, ← cdot_TC, ← cdot_TC, TC_io hΦ ha F, cdot_incl]
  rw [← hP l, ← Lw_omega (cs := cs') hGI hΦ ha, key, key, TC_io hΦ ha F, TC_io hΦ ha F, ← Lw_omega (cs := cs) hGJ H.rootSystem H.h4_simple]
  congr 1
  refine restrict_omega hΦ H m (fun r hr => ?_) _ _
  obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs) hGJ H.rootSystem H.h4_simple hr
  rw [cval_TC hGJ]; exact mul_ne_zero two_ne_zero (hy u hu)

include hΦ ha F H hGI hGJ in
/-- Proposition 8.12 -/
theorem sol_io (hsI : Submodule.span ℝ (range a) = ⊤) (hord : χ.order = χ'.order) {S : Set (I → ℂ)} (hS : IsOpen S) (hN : ∀ y, io π d y ∈ S → ∀ b ∈ roots cs, pr MJ b y ≠ 0) {f : (I → ℂ) → ℂ} (hf : ∀ z ∈ S, IsSolm cs' χ' m f z) :
    ∀ y ∈ io π d ⁻¹' S, IsSolm cs χ m (f ∘ io π d) y := by
  have hU : IsOpen (io π d ⁻¹' S) := hS.preimage (io π d).continuous
  have hd : ∀ y ∈ io π d ⁻¹' S, fderiv ℂ (f ∘ io π d) y = (fderiv ℂ f (io π d y)).comp (io π d) := fun y hy =>
    ((hf _ hy).1.differentiableAt.hasFDerivAt.comp y (io π d).hasFDerivAt).fderiv
  refine (SOLM.sol_iff cs χ m hU).2 ⟨fun y hy => (hf _ hy).1.comp ((io π d).analyticAt y), fun y hy => ⟨fun ξ η => ?_, ?_⟩⟩
  · obtain ⟨g1, g2⟩ := sol_deriv (hf _ hy)
    have h1 : HasFDerivAt (fun w => fderiv ℂ f (io π d w) (io π d η)) ((ContinuousLinearMap.apply ℂ ℂ (io π d η)).comp ((fderiv ℂ (fderiv ℂ f) (io π d y)).comp (io π d))) y :=
      (ContinuousLinearMap.apply ℂ ℂ (io π d η)).hasFDerivAt.comp y (g1.comp y (io π d).hasFDerivAt)
    have h2 : (fun w => fderiv ℂ (f ∘ io π d) w η) =ᶠ[𝓝 y] fun w => fderiv ℂ f (io π d w) (io π d η) := by
      filter_upwards [hU.mem_nhds hy] with w hw; rw [hd w hw]; rfl
    rw [h2.fderiv_eq, h1.fderiv]
    change fderiv ℂ (fderiv ℂ f) (io π d y) (io π d ξ) (io π d η) = _
    rw [g2]
    have h3 := congrArg (fun l : (J → ℂ) →L[ℂ] ℂ => l η) (Lam_io (m := m) (cs := cs) (cs' := cs') hΦ ha F H hGI hGJ hsI (hN y hy) ξ (fderiv ℂ f (io π d y)))
    refine Eq.trans h3 ?_
    rw [Lam_apply, hd y hy]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · rw [hd y hy]
    have := (hf _ hy).2.self_of_nhds.2
    rw [hord]; exact this

include hΦ ha F H hMI hGI hMJ hGJ in
/-- Proposition 8.12 -/
theorem wall_io (hm : 1 ≤ m) (hsI : Submodule.span ℝ (range a) = ⊤) (hord : χ.order = χ'.order) {ω' : I → I →₀ ℝ} (hω' : F8.IsFundamentalWeights MI ω') {p' : I → (I → ℂ) → ℂ} (hp' : IsEdgeBasism cs' χ' m ω' p')
    {ω : J → J →₀ ℝ} (hω : F8.IsFundamentalWeights MJ ω) {p : J → (J → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ tube MJ, p' i (io π d y) = (c : ℂ) * p (π i) y := by
  obtain ⟨e1, e2⟩ := edge_facts hMI hm hω' hp' i
  obtain ⟨-, e4⟩ := edge_facts hMJ hm hω hp (π i)
  have hG := (BOUNDM.good_tube cs' χ' m hMI)
  have hG2 := (BOUNDM.good_tube cs χ m hMJ)
  have hcl : ∀ y ∈ closure (tube MJ), io π d y ∈ closure (tube MI) := fun y hy =>
    map_mem_closure (io π d).continuous hy fun z hz => tube_io hΦ ha F hGI hGJ hz
  have hB : BVm cs χ m (tube MJ) (p' i ∘ io π d) := by
    refine ⟨fun y hy => ?_, (hp'.1 i).2.comp (io π d).continuous.continuousOn hcl⟩
    exact sol_io hΦ ha F H hGI hGJ hsI hord hG.1 (fun y hy' => reg_of_io (cs' := cs') hΦ ha F H hGI hGJ (nm_iff.1 hG.2.2.1 _ hy')) (hp'.1 i).1 y (tube_io hΦ ha F hGI hGJ hy)
  have hex := BOUNDM.expand cs χ m hm hMJ hω hp.1 hp.2 hB
  have hωc : ∀ j, cv (ω j) ∈ closure (tube MJ) := fun j => by rw [CLBOUND.cv_re2c]; exact CLBOUND.re2c_cl cs χ hMJ (CLBOUND.wt_cl hω j)
  have hz : ∀ y ∈ closure (tube MJ), p' i (io π d y) = p' i (io π d (cv (ω (π i)))) * p (π i) y := fun y hy => by
    refine (hex y hy).trans ((Finset.sum_eq_single (π i) (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h).trans rfl)
    have h0 : (p' i ∘ io π d) (cv (ω j)) = 0 := by
      refine e1 _ (hcl _ (hωc j)) ?_
      rw [pr_io hΦ ha F hGI hGJ, Z3Sec.pr_om hω]
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hj]
    rw [h0, zero_mul]
  -- the factor is real and positive
  obtain ⟨x, hx⟩ : ∃ x, x ∈ oCh MJ := och_ex H hGJ
  have hx1 := hz _ (subset_closure (tube_re hx))
  have hx2 : io π d (re2c x) = re2c fun i => ray π d i * x (π i) := funext fun i => by rw [io_apply]; simp [re2c]
  have hx3 : (fun i => ray π d i * x (π i)) ∈ oCh MI := fun k => by
    have := tube_io hΦ ha F hGI hGJ (tube_re hx) k
    rwa [hx2, OBEDGE.pr_re2c, Complex.ofReal_re] at this
  obtain ⟨u1, u2⟩ := e2 _ hx3
  obtain ⟨v1, v2⟩ := e4 _ hx
  rw [← hx2] at u1 u2
  refine ⟨(p' i (io π d (re2c x))).re / (p (π i) (re2c x)).re, div_pos u2 v2, fun y hy => ?_⟩
  rw [hz y (subset_closure hy)]
  congr 1
  have w1 : p' i (io π d (re2c x)) = (((p' i (io π d (re2c x))).re : ℝ) : ℂ) := Complex.ext rfl u1
  have w2 : p (π i) (re2c x) = (((p (π i) (re2c x)).re : ℝ) : ℂ) := Complex.ext rfl v1
  have w3 : (((p (π i) (re2c x)).re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 v2.ne'
  rw [Complex.ofReal_div, eq_div_iff w3, ← w1, ← w2]
  exact hx1.symm

include hΦ ha F H hMI hGI hMJ hGJ in
/-- Proposition 8.12 -/
theorem real_io (hm : 1 ≤ m) (hsI : Submodule.span ℝ (range a) = ⊤) (hord : χ.order = χ'.order) (hχ : ∀ i, χ'.colour i = χ.colour (π i)) {R' : Reg cs' → Set ((I → ℂ) → ℂ)} {R : Reg cs → Set ((J → ℂ) → ℂ)}
    (hR' : IsRl cs' χ' m R') (hR : IsRl cs χ m R) (e : Reg cs) (e' : Reg cs') (he : vc cs' e'.1 = io π d (vc cs e.1)) {f : (I → ℂ) → ℂ} (hf : f ∈ R' e') : f ∘ io π d ∈ R e := by
  let P : (J → ℂ) → Prop := fun y => ∀ (e : Reg cs) (e' : Reg cs') (f : (I → ℂ) → ℂ), vc cs e.1 = y → vc cs' e'.1 = io π d y → f ∈ R' e' → f ∘ io π d ∈ R e
  let Rg : Set (J → ℂ) := {x | x ∈ univ ∧ ∀ b ∈ roots cs, pr MJ b x ≠ 0}
  have hpc : IsPreconnected Rg := Z3Flat.reg_conn cs isOpen_univ convex_univ
  have hregd : ∀ e : Reg cs, vc cs e.1 ∈ Rg := fun e => ⟨trivial, fun b hb => pr_ne cs hb e.2⟩
  -- the property goes along each convex set
  have mv : ∀ S' : Set (I → ℂ), Nice cs' S' → ∀ y₁ y₂, io π d y₁ ∈ S' → io π d y₂ ∈ S' → P y₁ → P y₂ := fun S' hS' y₁ y₂ h1 h2 hP e₂ e₂' f h3 h4 hf => by
    have hN : ∀ y, io π d y ∈ S' → ∀ b ∈ roots cs, pr MJ b y ≠ 0 := fun y hy => reg_of_io (cs' := cs') hΦ ha F H hGI hGJ (nm_iff.1 hS'.2.2 _ hy)
    have hS : Nice cs (io π d ⁻¹' S') := ⟨hS'.1.preimage (io π d).continuous, hS'.2.1.is_linear_preimage ⟨(io π d).map_add, fun c x => by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]⟩, nm_iff.2 hN⟩
    obtain ⟨F', hF', hFf⟩ := rl_ex hMI hR'.form hS' (e := e₂') (by rw [h4]; exact h2) hf
    obtain ⟨e₁, he₁⟩ := Z3Flat.reg_of hS.2.2 (show y₁ ∈ io π d ⁻¹' S' from h1)
    obtain ⟨e₁', he₁'⟩ := Z3Flat.reg_of hS'.2.2 h1
    have h5 := hP e₁ e₁' F' he₁ he₁' (hF'.2 e₁' (by rw [he₁']; exact h1))
    obtain ⟨G, hG, hGF⟩ := rl_ex hMJ hR.form hS (e := e₁) (by rw [he₁]; exact h1) h5
    have h6 := sol_io (cs := cs) (χ := χ) hΦ ha F H hGI hGJ hsI hord hS'.1 hN hF'.1
    obtain ⟨V, hV, hVo, hV1⟩ := eventually_nhds_iff.1 hGF
    have h7 : EqOn G (F' ∘ io π d) (io π d ⁻¹' S') := sol_eqOn cs χ m hS.2.1 hG.1 h6 hVo (z₀ := y₁) h1 (by rw [← he₁]; exact hV1) (fun z hz _ => hV z hz) hS.1
    have h8 : G =ᶠ[𝓝 (vc cs e₂.1)] f ∘ io π d := by
      have k1 : ∀ᶠ z in 𝓝 (vc cs e₂.1), z ∈ io π d ⁻¹' S' := hS.1.mem_nhds (by rw [h3]; exact h2)
      have k2 : ∀ᶠ z in 𝓝 (vc cs e₂.1), F' (io π d z) = f (io π d z) := by
        have k0 : ∀ᶠ z in 𝓝 (io π d (vc cs e₂.1)), F' z = f z := by rw [h3, ← h4]; exact hFf
        exact (io π d).continuous.continuousAt.eventually k0
      filter_upwards [k1, k2] with z hz hz'
      rw [h7 hz]; exact hz'
    exact rl_congr hR.form h8 (hG.2 e₂ (by rw [h3]; exact h2))
  -- on the chamber
  obtain ⟨ω, p, hω, hp, hs⟩ := hR.span
  obtain ⟨ω', p', hω', hp', hs'⟩ := hR'.span
  choose c hc hcp using fun i => wall_io (m := m) (cs := cs) (cs' := cs') (χ := χ) (χ' := χ') hΦ ha F H hMI hGI hMJ hGJ hm hsI hord hω' hp' hω hp i
  obtain ⟨x, hx⟩ : ∃ x, x ∈ oCh MJ := och_ex H hGJ
  have hx0 : re2c x ∈ tube MJ := tube_re hx
  have hP0 : P (re2c x) := fun e e' f h1 h2 hf => by
    obtain ⟨k, hk⟩ := (hs' e' (by rw [h2]; exact tube_io hΦ ha F hGI hGJ hx0) f).1 hf
    refine (hs e (by rw [h1]; exact hx0) _).2 ⟨fun j => ∑ i with π i = j, k i * c i, ?_⟩
    have k1 : ∀ᶠ z in 𝓝 (vc cs e.1), f (io π d z) = ∑ i, (k i : ℂ) * (ODDPLAN.uS χ' m i * p' i (io π d z)) := by
      have k0 : ∀ᶠ z in 𝓝 (io π d (vc cs e.1)), f z = ∑ i, (k i : ℂ) * (ODDPLAN.uS χ' m i * p' i z) := by rw [h1, ← h2]; exact hk
      exact (io π d).continuous.continuousAt.eventually k0
    filter_upwards [k1, (BOUNDM.good_tube cs χ m hMJ).1.mem_nhds (by rw [h1]; exact hx0 : vc cs e.1 ∈ tube MJ)] with z hz hz'
    refine hz.trans ?_
    rw [← Finset.sum_fiberwise Finset.univ π]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.1 hi).2
    have hu : ODDPLAN.uS χ' m i = ODDPLAN.uS χ m j := by
      show (if χ'.colour i = true then _ else _ : ℂ) = if χ.colour j = true then _ else _
      rw [hχ, hi']
    rw [hcp i z hz', hu, hi']; ring
  have hall : P (vc cs e.1) := by
    refine hpc.induction₂' (fun x y => P x → P y) (fun y hy => ?_) (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) ⟨trivial, nm_iff.1 (BOUNDM.good_tube cs χ m hMJ).2.2.1 _ hx0⟩ (hregd e) hP0
    obtain ⟨r, hr, hsm⟩ := Z3Flat.small_ex cs' (io π d y)
    obtain ⟨S', hS', -, h1, -⟩ := Z3Flat.nice_ex (Z3Flat.small_ball hr hsm) (Metric.mem_ball_self hr) (reg_io hΦ ha F H hGI hGJ hy.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hS'.1.preimage (io π d).continuous).mem_nhds h1)] with z hz
    exact ⟨mv S' hS' y z h1 hz, mv S' hS' z y hz h1⟩
  exact hall e e' f rfl he hf

include hΦ ha F H hMI hGI hMJ hGJ in
/-- Proposition 8.12 -/
theorem sig_io (hm : 1 ≤ m) (hsI : Submodule.span ℝ (range a) = ⊤) (hord : χ.order = χ'.order) (hχ : ∀ i, χ'.colour i = χ.colour (π i)) {R' : Reg cs' → Set ((I → ℂ) → ℂ)} {R : Reg cs → Set ((J → ℂ) → ℂ)}
    (hR' : IsRl cs' χ' m R') (hR : IsRl cs χ m R) {x : J → ℂ} (hx : x ∈ Sig cs χ m R) : io π d x ∈ Sig cs' χ' m R' := by
  -- a regular point near `x`, and an upstairs set around its image
  obtain ⟨S₀, hS₀, -⟩ := id hx
  obtain ⟨n1, ⟨u₀, hu₀⟩, n2, -⟩ := sector_nice hS₀
  obtain ⟨r, hr, hsm⟩ := Z3Flat.small_ex cs' (io π d x)
  obtain ⟨u, hu1, hu2⟩ : ∃ u, io π d u ∈ Metric.ball (io π d x) r ∧ u ∈ S₀ := by
    have h1 := Z3Flat.seg_tend n1.1 n1.2.1 hu₀ n2
    have h2 : ∀ᶠ z in 𝓝[S₀] x, io π d z ∈ Metric.ball (io π d x) r := ((io π d).continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hr)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, k1, k2⟩ := ((h1.eventually h2).and (h1.eventually self_mem_nhdsWithin)).exists
    exact ⟨_, k1, k2⟩
  have hur : ∀ b ∈ roots cs, pr MJ b u ≠ 0 := nm_iff.1 n1.2.2 u hu2
  obtain ⟨S', hS', -, h1, h2⟩ := Z3Flat.nice_ex (Z3Flat.small_ball hr hsm) hu1 (reg_io hΦ ha F H hGI hGJ hur)
  have hN : ∀ y, io π d y ∈ S' → ∀ b ∈ roots cs, pr MJ b y ≠ 0 := fun y hy => reg_of_io (cs' := cs') hΦ ha F H hGI hGJ (nm_iff.1 hS'.2.2 _ hy)
  have hS : Nice cs (io π d ⁻¹' S') := ⟨hS'.1.preimage (io π d).continuous, hS'.2.1.is_linear_preimage ⟨(io π d).map_add, fun c x => by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]⟩, nm_iff.2 hN⟩
  have hseg : ∀ s : ℝ, 0 < s → s ≤ 1 → x + (s : ℂ) • (u - x) ∈ io π d ⁻¹' S' := fun s h3 h4 => by
    have := Z3Flat.seg_mem hS'.1 hS'.2.1 h1 h2 h3 h4
    show io π d _ ∈ S'
    rwa [map_add, map_smul, map_sub]
  have hT : Tendsto (fun s : ℝ => x + (s : ℂ) • (u - x)) (𝓝[>] 0) (𝓝[io π d ⁻¹' S'] x) :=
    tendsto_nhdsWithin_iff.2 ⟨Z3Flat.dir_tend x _, by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using hseg s hs.1 hs.2⟩
  have hxS : x ∈ closure (io π d ⁻¹' S') := mem_closure_of_tendsto (tendsto_nhds_of_tendsto_nhdsWithin hT) (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using hseg s hs.1 hs.2)
  have hL := (sig_iff hMJ hR.form hS hxS).1 hx
  refine (sig_iff hMI hR'.form hS' h2).2 fun f hf => ?_
  obtain ⟨c', hc'⟩ := Z3Flat.lim_ex hMI hS' hf.1 h2
  obtain ⟨y, hy⟩ := hL (f ∘ io π d) ⟨sol_io hΦ ha F H hGI hGJ hsI hord hS'.1 hN hf.1, fun e he => by
    obtain ⟨e', he'⟩ := Z3Flat.reg_of hS'.2.2 (show io π d (vc cs e.1) ∈ S' from he)
    exact real_io hΦ ha F H hMI hGI hMJ hGJ hm hsI hord hχ hR' hR e e' he' (hf.2 e' (by rw [he']; exact he))⟩
  refine ⟨y, ?_⟩
  have h3 : Tendsto (io π d) (𝓝[io π d ⁻¹' S'] x) (𝓝[S'] (io π d x)) := tendsto_nhdsWithin_iff.2 ⟨(io π d).continuous.continuousAt.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  rw [← tendsto_nhds_unique ((hc'.comp h3).comp hT) (hy.comp hT)]
  exact hc'
end Main

section Cox
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {a : B → E}

/-- the order of a product of the reflections in the simple roots is the order of the word in the Coxeter group -/
theorem word_order (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) (l : List B) :
    orderOf (coxElt a l) = orderOf (cs.wordProd l) := by
  show _ = orderOf (l.map cs.simple).prod
  rw [orderOf_eq_orderOf_iff]
  intro n
  have key : ∀ (n : ℕ) (v : B →₀ ℝ), ((coxElt a l) ^ n) (Tr a v) = Tr a (F16.CoxeterSystem.geometricRepresentation cs ((l.map cs.simple).prod ^ n) v) := fun n => by
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ, pow_succ, map_mul]
      show ((coxElt a l) ^ n) (coxElt a l (Tr a v)) = _
      rw [coxElt_Tr (cs := cs) hG hΦ hs, ih]; rfl
  constructor
  · intro h
    refine F16.Glue.geometricRepresentation_injective cs ?_
    refine LinearMap.ext fun v => DFunLike.coe_injective (Tr_inj hs ?_)
    rw [← key n v, h, map_one]; rfl
  · intro h
    refine LinearIsometryEquiv.ext fun x => ?_
    have hx : x ∈ Submodule.span ℝ (Set.range a) := by rw [hsp]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← Tr_simple (a := a) i, key n, h, map_one]; rfl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]; rfl
    | smul c x _ hx => rw [map_smul, hx]; rfl

/-- the order of the Coxeter element does not depend on the order of the factors -/
theorem order_same (cs : CoxeterSystem M W) (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) {l l' : List B} (hl : IsOrder l) (hl' : IsOrder l') :
    orderOf (coxElt a l) = orderOf (coxElt a l') := by
  rw [word_order (cs := cs) hG hΦ hs hsp, word_order (cs := cs) hG hΦ hs hsp]
  exact JALL.orderOf_isConj (JALL.cox_conj cs (l := l) (m := l') hl hl')

end Cox

/-- the angle of two walls of a chamber is `π/m`: `⟨γ_j, γ_l⟩ = -2 cos(π/m)`, `m` the order of the product of the two reflections -/
theorem wall_angle {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype J]
    {Ψ : Set V} {γ : J → V} (h : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ γ) (hsp : ⊤ ≤ Submodule.span ℝ (Set.range γ))
    {j l : J} (hjl : j ≠ l) : 2 ≤ orderOf (FOLDU.refl (γ j) * FOLDU.refl (γ l)) ∧
      inner ℝ (γ j) (γ l) = -2 * Real.cos (Real.pi / orderOf (FOLDU.refl (γ j) * FOLDU.refl (γ l))) := by
  classical
  let B : Module.Basis J ℝ V := Module.Basis.mk hs.indep hsp
  have hB : ∀ i, B i = γ i := fun i => by simp [B]
  have hB' : (B : J → V) = γ := funext hB
  have hW : HeadA3.Wgrp (B : J → V) = simpleGroup γ := by rw [hB']; rfl
  have hR : ∀ b ∈ HeadA3.Roots (B : J → V), b ∈ Ψ := by
    rintro b ⟨w, hw, i, rfl⟩
    rw [hW] at hw
    rw [hB]
    have hw' := simple_le hs hw
    exact group_stable h hw' _ (hs.mem i)
  let C : HeadA3.Cox J V :=
    { al := B
      norm_two := fun i => by rw [hB]; exact h.norm _ (hs.mem i)
      fin := by rw [hW]; exact finite_simpleGroup h hs
      simple := fun b hb => by
        obtain ⟨n, hn, h1⟩ := hs.sign b (hR b hb)
        have h2 : ∀ i, B.repr b i = n i := by
          intro i
          have : b = ∑ k, n k • B k := by rw [hn]; simp only [hB]
          rw [this, Module.Basis.repr_sum_self]
        simp only [h2]; exact h1 }
  have := C.inner_eq hjl
  rw [show C.al j = γ j from hB j, show C.al l = γ l from hB l] at this
  exact this

/-- **the restriction of an invariant function is invariant**: each element of `W` is the restriction of an element of `W'` -/
theorem inv_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I J : Type*} [Fintype I] [Fintype J] {Φ : Set E} {a : I → E} {U : Submodule ℝ E} {Ψ : Set U} {γ : J → U} {π : I → J} [FiniteDimensional ℝ E]
    (H : RestrictHyp Φ a U Ψ γ π) {P : E × E → ℂ} (hP : ∀ g ∈ reflGroup Φ, ∀ z : E × E, P (g z.1, g z.2) = P z) :
    ∀ g ∈ reflGroup Ψ, ∀ z : U × U, P (incl (g z.1, g z.2)) = P (incl z) := fun g hg z => by
  obtain ⟨g', hg', hl⟩ := H.h0 g hg
  rw [← hP g' hg' (incl z)]
  exact congrArg P (Prod.ext (hl z.1).symm (hl z.2).symm)

/-- Proposition 8.12 -/
theorem fold_new (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (Φ : Set E) (a : I → E) (π : I → J) (d : I → ℝ) (M : J → J → ℝ)
    (hΦ : IsRootSystem Φ) (ha : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    (hπ : Function.Surjective π) (hd : ∀ i, 0 < d i) (hort : ∀ i k, i ≠ k → π i = π k → ⟪a i, a k⟫_ℝ = 0)
    (hM : ∀ J' L, J' ≠ L → ∀ j, π j = J' → ∑ i with π i = L, -⟪a i, a j⟫_ℝ * d i = M L J' * d j) :
    -- the products `r_J` preserve `U` and act on it as the reflections in the `g_J`
    (∀ (j : J) (x : foldSpace a π d),
      (coxElt a (blockList π j)) (x : E) = (FOLDU.refl (⟨blockVec a π d j, Submodule.subset_span ⟨j, rfl⟩⟩ : foldSpace a π d) x : E)) ∧
    -- they generate a finite reflection group `W` on `U`, with the simple roots `g_J` up to scale
    (∀ j, ∃ t : ℝ, 0 < t ∧ (foldSimple a π d j : E) = t • blockVec a π d j) ∧
    (IsRootSystem (foldRoots a π d) ∧ IsSimpleSystem (foldRoots a π d) (foldSimple a π d) ∧ Finite (reflGroup (foldRoots a π d))) ∧
    reflGroup (foldRoots a π d) = Subgroup.closure (Set.range fun j => FOLDU.refl (foldSimple a π d j)) ∧
    -- the bonds of the diagram
    (∀ j l, j ≠ l → 2 ≤ orderOf (FOLDU.refl (foldSimple a π d j) * FOLDU.refl (foldSimple a π d l)) ∧
      4 * Real.cos (Real.pi / orderOf (FOLDU.refl (foldSimple a π d j) * FOLDU.refl (foldSimple a π d l))) ^ 2 = M j l * M l j) ∧
    -- `W` is irreducible
    Irred (reflGroup (foldRoots a π d)) ∧
    ∀ (MI : CoxeterMatrix I) (W' : Type) [Group W'] [Finite W'] (cs' : CoxeterSystem MI W'), IsIrreducible MI → IsGram MI a →
    ∀ (MJ : CoxeterMatrix J) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem MJ W), IsIrreducible MJ → IsGram MJ (foldSimple a π d) →
    ∀ (χ' : Bicolouring cs') (χ : Bicolouring cs), (∀ i, χ'.colour i = χ.colour (π i)) →
      -- the Coxeter numbers are equal
      χ.order = χ'.order ∧
      ∀ m : ℕ, 1 ≤ m → ∀ R' R, IsRl cs' χ' m R' → IsRl cs χ m R →
        -- `Σ(W) ⊆ Σ(W')`
        (∀ (x : J → ℂ) (y : I → ℂ), TC a y = incl (TC (foldSimple a π d) x) → x ∈ Sig cs χ m R → y ∈ Sig cs' χ' m R') ∧
        -- the restriction of an invariant form that is positive on `Σ(W') ∖ {0}`
        ∀ P : E × E → ℂ, IsForm ⊤ (m * χ'.order + 2) P → (∀ g ∈ reflGroup Φ, ∀ z : E × E, P (g z.1, g z.2) = P z) →
          (∀ y ∈ Sig cs' χ' m R', y ≠ 0 → 0 < (P (TC a y)).re) →
          IsForm ⊤ (m * χ.order + 2) (fun z : foldSpace a π d × foldSpace a π d => P (incl z)) ∧
          (∀ g ∈ reflGroup (foldRoots a π d), ∀ z : foldSpace a π d × foldSpace a π d, P (incl (g z.1, g z.2)) = P (incl z)) ∧
          ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (P (incl (TC (foldSimple a π d) x))).re := by
  have F : IsFolding a π d (fun j l => M l j) :=
    ⟨hπ, hd, hort, fun j l hjl i hi => by rw [← hM j l hjl i hi]; exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]⟩
  obtain ⟨H, H2⟩ := fold_u hΦ ha hI F
  have hpos : ∀ j, ∃ t : ℝ, 0 < t ∧ foldSimple a π d j = t • (⟨blockVec a π d j, Submodule.subset_span ⟨j, rfl⟩⟩ : foldSpace a π d) := fun j => by
    refine ⟨√2 / ‖blockVec a π d j‖, ?_, rfl⟩
    have h0 : blockVec a π d j ≠ 0 := fun h0 => H.h4_simple.indep.ne_zero j (by ext; simp [foldSimple, h0])
    positivity
  haveI : Nonempty J := ⟨π (Classical.arbitrary I)⟩
  have s1 := THMRED.span_top hΦ ha hI
  have s2 := THMRED.span_top H.rootSystem H.h4_simple H.h3_irred
  refine ⟨fun j x => ?_, fun j => ?_, ⟨H.rootSystem, H.h4_simple, H.finite⟩, fold_group hΦ ha F, fun j l hjl => ?_, H.h3_irred, ?_⟩
  · obtain ⟨t, ht, e⟩ := hpos j
    rw [block_lift hΦ ha F j x, e, FOLDU.refl_smul ht.ne']
  · obtain ⟨t, ht, e⟩ := hpos j
    exact ⟨t, ht, by rw [e]; rfl⟩
  · have hb := wall_angle H.rootSystem H.h4_simple s2.ge hjl
    refine ⟨hb.1, ?_⟩
    have := (H2 j l hjl).2
    rw [hb.2] at this
    linear_combination this
  · intro MI W' _ _ cs' hMI hGI MJ W _ _ cs hMJ hGJ χ' χ hχ
    obtain ⟨l, hl, hl'⟩ := order_ex hGJ H.rootSystem H.h4_simple s2 χ
    obtain ⟨l₁, hl₁, hl₁'⟩ := order_ex hGI hΦ ha s1 χ'
    obtain ⟨l₂, hl₂, hl₂'⟩ := H.h3_order l hl
    have hord : χ.order = χ'.order := by rw [← hl', ← hl₁', hl₂']; exact order_same cs' hGI hΦ ha s1 hl₂ hl₁
    refine ⟨hord, fun m hm R' R hR' hR => ?_⟩
    have key : ∀ (x : J → ℂ) (y : I → ℂ), TC a y = incl (TC (foldSimple a π d) x) → x ∈ Sig cs χ m R → y ∈ Sig cs' χ' m R' := fun x y h hx => by
      obtain ⟨Q, hQ, -⟩ := PLZ1S.Q_ex ha s1
      have h1 : y = io π d x := by rw [← hQ y, h, ← TC_io hΦ ha F, hQ]
      rw [h1]; exact sig_io hΦ ha F H hMI hGI hMJ hGJ hm s1 hord hχ hR' hR hx
    refine ⟨key, fun P hP hi hp => ⟨by rw [hord]; exact isForm_restrict hP, inv_restrict H hi, fun x hx hx0 => ?_⟩⟩
    rw [← TC_io hΦ ha F]
    refine hp _ (key x _ (TC_io hΦ ha F x) hx) fun h0 => hx0 ?_
    funext j
    obtain ⟨i, rfl⟩ := hπ j
    have h1 := congrFun h0 i
    rw [io_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (ray_pos F i).ne')

/-- the clauses on the sets `Σ` -/
theorem sigma_new : PLZ1S.UNIT_FOLDSIG := by
  intro E _ _ _ I J _ _ _ _ _ Φ a π d M hΦ ha hI hπ hd hort hM MI W' _ _ cs' hMI hGI MJ W _ _ cs hMJ hGJ χ' χ hχ m hm R' R hR' hR
  have key := ((((fold_new E I J Φ a π d M hΦ ha hI hπ hd hort hM).2.2.2.2.2.2 MI W' cs' hMI hGI MJ W cs hMJ hGJ χ' χ hχ).2 m hm R' R hR' hR).1)
  have F : IsFolding a π d (fun j l => M l j) :=
    ⟨hπ, hd, hort, fun j l hjl i hi => by rw [← hM j l hjl i hi]; exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]⟩
  refine ⟨key, fun P hp x hx hx0 => ?_⟩
  rw [← TC_io hΦ ha F]
  refine hp _ (key x _ (TC_io hΦ ha F x) hx) fun h0 => hx0 ?_
  funext j
  obtain ⟨i, rfl⟩ := hπ j
  have h1 := congrFun h0 i
  rw [io_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (ray_pos F i).ne')

end MilnorFibres.Folding
