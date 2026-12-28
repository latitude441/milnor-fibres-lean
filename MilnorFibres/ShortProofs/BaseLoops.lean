/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.FullLoops
import Library.MilnorSteps.TurnSmul
import Library.MilnorSteps.HalfO
import Library.MilnorSteps.RegRg
import Library.MilnorSteps.FctCongr
import Library.MilnorSteps.TurnHtpy
import MilnorFibres.ShortProofs.PeriodMap

/-!
# Proposition A.13

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

By Lemma A.17, evaluation identifies $\cM\setminus\{0\}$ with $U\setminus\{0\}$ for $U=H^0(\mathcal B(V),\cO(1))^*$, taking $*$ to scalar multiplication. Homogeneity and compactness of the unit sphere extend this to a homeomorphism at zero. Here $W$ acts linearly and conjugation gives a commuting real form. On it the $s_j$ are reflections, their fixed spaces being homeomorphic to $\R^{n-1}$, and bound the image chamber. For an invariant metric its angles are $\pi/\operatorname{ord}(s_is_j)$, so matching inward unit normals gives a $W$-isometry onto $V$. Complexifying gives $\Psi$ with the required symmetries and scaling laws, since $e^{\pi\ii/D}*z=\zeta z$.

Let $F$ have as columns the gradients of a basis of transported functions $\widehat Q=Q\circ\Psi^{-1}$. These functions have degree $\kappa$, so $\Theta=dF\,F^{-1}$ is dilation-invariant, single-valued by constant basis changes and $W$-equivariant. For $n=1$, where $\Psi$ was given above, homogeneity of degree $\kappa$ gives $\Theta=(\kappa-1)\,dx/x=\Omega$. Let $n\ge2$. Near a single mirror $b=0$ use the local isomorphism $y$ of Proposition A.16 with corresponding mirror $b'=0$. For $J=(dy)^\top$ the chain rule gives
\[
\Theta=dJ\,J^{-1}+J(y^*\Omega)J^{-1}.
\]
The logarithmic residue $mJ\pi_{b'}J^{-1}$ commutes with $s_b$ and has image $\C b$ since $Jb'=\grad(b'\circ y)$ there. Hence it equals $m\pi_b$. Thus $\Theta-\Omega$ extends over $\VC$ by Hartogs and vanishes since its coefficients have degree $-1$. Homogeneity now makes the $\widehat Q$ flat functions of level $m$.

By (A.17) and Lemma 3.2,
\[
\widehat Q_j(x)=r_jq_j(x),\qquad
\widehat Q_j(\zeta^{-m}x)=\ii^{-m}r_jq_j(x)
\quad(x\in C),\qquad r_j>0 .
\]
Indeed the first line of (A.17) fixes the phase and vanishing wall, and the second multiplies every value by $\ii^{-m}$.

Fix $x_l>0$ for $l\ne j$ in (A.17) and let $x_j=\delta\downarrow0$. By (A.11) the fan loop shrinks, since the other coordinates change by $O(\delta)$. Either joining path limits into $H_j=\{\alpha_j=0\}$ alone by the half-plane argument for $\mathcal C$. Cover its limiting image under $\Psi$ by a chain of small $s_j$-invariant balls meeting no other mirror. Continuing from the corresponding chamber through this chain, $\widehat Q_j$ remains $\alpha_j^{m+1}$ times a unit by the rank-one normal form of Lemma A.1, since vanishing along $H_j$ persists on overlaps.

Thus on the shrinking loop and its image, taking the closing segment straight in $Q^{s_jO}$,
\[
(m+1)\pi=\Delta\arg Q_j
=(m+1)\Delta\arg\alpha_j+o(1).
\]
Reflected endpoints force $\Delta\arg\alpha_j=\pi$ for small $\delta$. This identifies the positive half turn modulo $s_j$, consistently through the overlaps since $\alpha_j^2$ measures winding in each local quotient. Both loop assertions follow.

Comparing (A.16) with (3.3) gives a common $r_j=r$ by (A.1). Replace $\Psi$ by $r^{1/\kappa}\Psi$.

The same proof step by step, with the names of the Lean lemmas:

(a) THE MAP. This is in four modules. `LinearModel`: a linear action of `W` on a real space that is homeomorphic to `V` with its action is the geometric representation, by the unit normals and the angles `π/ord(s_i s_j)`. `EvaluationMap`: the evaluation of the functions of weight one, from Lemma A.17 for `X = V`, is linear for `W` and antilinear for the conjugation; the complex extension of the linear model gives `Ψ` with the symmetries.
`ConnectionComparison`: the difference of the connections `Θ` and `Ω` is bounded at the mirrors, extends by Hartogs, and vanishes since it has the degree `-1`; rank one is done by the degree alone. `PeriodMap`: with the local models of Proposition A.16 the transported coordinate functions are flat functions of level `m` (`period_new`). The two scaling rules follow from the action `*` (`fullW`).
(b) THE PATHS. Along the two paths of (A.17) each step changes the sign of a moving coordinate; this gives the phases and the vanishing walls (`base_labels`, `path_sector`, `moving`, `ray_value`, `start_chart`, `end_chart`, `pair_sign`, `chamber_phase`, `phase_value`, `qc_path_new`). So `Q_j = r_j q_j` on `C` and with the factor `i^(-m)` on `ζ^(-m) C`, `r_j > 0`, by Lemma 3.2 (`chamber_value`, `chamber_germ`).
(c) THE SHRINKING LOOP. Fix `x_l > 0`, `l ≠ j`, and let `x_j = δ ↓ 0`. The other coordinates change by `O(δ)`, so the fan loop stays in a given neighbourhood of the limit point, on no mirror, and each continuation has the stated value on the way (`regular_star`, `cross_coeff`, `fan_continuation`, `pairing`, `loopO_new`).
(d) THE IMAGE. The joining path for `x_j = 0` meets the mirror `H_j` only. A continuation of `Q_j` near its image is `α_j^(m+1)` times a unit. On the loop with the straight closing segment the argument of `Q_j` changes by `(m+1)π`, so the argument of `α_j` by `π + o(1)`; the reflected ends make it `π`. This is the positive half turn modulo `s_j` (`hf_normal`, `hf_dj_new`, `regular_turns`), and it is carried along the joining path, for each of the two paths (`carry_turn`, `rotated_chamber`).
(e) THE SCALE. The monodromy formulas (A.16) and (3.3) give one common factor `r_j = r` (`along`, `combination`, `pull_along`, `monodromy_row`, `loop_mono_new`, `common_factor`); it is put into the functions `q_j` (`normalize_wall`).
DIFFERENCES TO THE PROOF AS PRINTED. Lemma A.17 and Proposition A.16 are quoted from `Library/`, as the text quotes them. The extension of the evaluation over `0` is a part of the Lean statement of Lemma A.17. The Lean statement of Proposition A.16 has one global coordinate; `period_of` uses only the local models. The Lean proofs of these two statements in `Library/` take the period theorem of the library, so the order in Lean differs from the print below them, without a circle.

FIDELITY STATEMENT

The statement of the paper:

There is a homeomorphism $\Psi\colon\cM\to\VC$ with $\Psi(0)=0$ and $\Psi(C)=C$ that commutes with $W$, complex conjugation and $\zeta$ and satisfies $\Psi(r^\kappa z)=r\Psi(z)$ for $r>0$ and $\Psi(\varrho_{\kappa t}z)=e^{\ii t}\Psi(z)$ for $t\in\R$. For the functions $q_j$ of Lemma 3.2, scaled suitably, $q_j\circ\Psi=Q_j$ on $C$, with $Q_j$ as in (A.17). If we join $\inter\St(O)$ with $C$ by the paths of the first line of (A.17), then $\Psi$ carries the loops $T_j$ of (A.16) to the loops $T_j$ of (3.3). If we join it with $\zeta^{-m}C$ by the paths of the second line, then $\Psi$ carries them to the images of the loops $T_j$ of (3.3) under the multiplication by $\zeta^{-m}$.

The Lean statement:

`full_loops_new`: there is a homeomorphism `Ψ` of `𝓜` onto `V_ℂ` with `FullSt` (`Ψ(0) = 0`, `Ψ(C) = C`, `Ψ` commutes with `W`, the conjugation and `ζ`, the two scaling rules, flat charts), there are functions `p_l` with the properties of Lemma 3.2 and the scaling (3.3) (`PNorm`) with `Q_l = q_l ∘ Ψ` on `C`, `q_l = uS l * p_l`; and for each `j`, all `x_l > 0`, `l ≠ j`, all small `δ = x_j > 0` and both lines of (A.17) (`σ = false`, `σ = true`) there is a loop path `γ` of the kind of the paper (`IsLoop`)
such that the image under `Ψ` of the path "back along the joining path, `γ`, `s_j` of the joining path" is homotopic with fixed ends, in the regular part of `V_ℂ`, to the half turn `T_j` at the point of `C`, for the second line multiplied by `ζ^(-m)`.
`full_c_new` is the part without the loops. `qc_path_new`: the two joining paths and the values of the continuations. `loopO_new`, `loop_mono_new`: the loop path and its monodromy. `hf_dj_new`: the half turn is in the convex set with which (3.3) is stated.
Differences: the print scales `Ψ`, here the common factor is in the `p_l` ("scaled suitably"); the print identifies loops up to homotopy with no word on `δ`, here the statement is for all small `δ`; the compared path is one explicit path for each `δ`. `W` is any finite irreducible Coxeter group, `m ≥ 2`, any two-colouring. No published theorem is cited.
-/
namespace MilnorFibres.BaseLoops
set_option linter.all false
set_option maxHeartbeats 2400000
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM
open STARM (Lst)
open SOLM (IsSolm)
open BOUNDM (BVm)
open HREALM (IsTurnm)
open OBEDGE (tube re2c cCh oCh prR pr_re2c)
open ODDPLAN (uS)
open Z3Wall (Tq)
open CLHREAL (wC)
open Set (Icc)
open PLZ5

section Half
open CLHREAL (PR mem_PR Dj mem_Dj)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

private theorem hf_normal (hM : F16.IsIrreducible M) (cs : CoxeterSystem M W)
    (j : B) (y : B → ℂ) (t : ℝ) :
    pr M (simpleRoot j) (hf M j y t) =
      Complex.exp (Real.pi * t * Complex.I) * pr M (simpleRoot j) y := by
  unfold hf
  rw [map_add, map_smul, PLZ5.pr_jj hM cs j, smul_eq_mul]
  ring

-- A positive root other than α_j sees a convex combination of its two
-- endpoint real parts. The normal coordinate travels in the upper half-plane.
theorem hf_dj_new (hM : F16.IsIrreducible M) (cs : CoxeterSystem M W) (j : B) {y : B → ℂ} (hy : ∀ l, 0 < (pr M (simpleRoot l) y).re) (hy0 : (pr M (simpleRoot j) y).im = 0) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : hf M j y t ∈ Dj cs 1 j := by
  have hpi := Real.pi_pos
  have he : Complex.exp (Real.pi * t * Complex.I) =
      (Real.cos (Real.pi * t) : ℂ) + (Real.sin (Real.pi * t) : ℂ) * Complex.I := by
    rw [show (Real.pi * t * Complex.I : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  refine (CLHREAL.mem_Dj cs).2 ⟨fun b hb hne => ?_, ?_⟩
  · have hp := CLHREAL.re_pos cs hb hy
    have hq := CLHREAL.re_pos cs (CLHREAL.sj_PR cs j hb hne) hy
    have hr : pr M b (wC cs (cs.simple j) y) =
        pr M (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) b) y := by
      rw [CLHREAL.pr_wC, cs.inv_simple]
    rw [← hr] at hq
    have blend : 2 * (pr M b (hf M j y t)).re =
        (1 + Real.cos (Real.pi * t)) * (pr M b y).re +
        (1 - Real.cos (Real.pi * t)) * (pr M b (wC cs (cs.simple j) y)).re := by
      unfold hf
      rw [HREALM.wC_simple, map_sub, map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul, he, CLHREAL.pr_cv]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.re_ofNat, Complex.im_ofNat, hy0]
      ring
    have lo := Real.neg_one_le_cos (Real.pi * t)
    rcases (Real.cos_le_one (Real.pi * t)).eq_or_lt with e | e
    · rw [e] at blend; linarith
    · linarith [mul_nonneg (show 0 ≤ 1 + Real.cos (Real.pi * t) by linarith) hp.le,
        mul_pos (sub_pos.mpr e) hq]
  · have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi * t by positivity) (by nlinarith)
    rw [hf_normal hM cs, he]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, hy0, mul_zero, add_zero, zero_add, mul_one, zero_mul]
    nlinarith [mul_pos hs (hy j)]
end Half

section Charts
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ω" => TWM.fundW M
local notation "I" => unitInterval
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "PP" => MP hM χ hm2 hst

private theorem basis_eval (l : B) (y : B → ℂ) :
    ∑ i, ((Pi.single l 1 : B → ℝ) i : ℂ) * y i = y l := by
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
    (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same]
  simp

private theorem interval_mul {E t : ℝ} (h : 0 ≤ E) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * E ∈ Icc 0 E :=
  ⟨mul_nonneg ht.1 h, (mul_le_of_le_one_left h ht.2)⟩

private theorem replace_pos {j : B} {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l)
    {δ : ℝ} (hd : 0 < δ) (l : B) : 0 < Function.update x j δ l := by
  by_cases h : l = j
  · simpa [h] using hd
  · rw [Function.update_of_ne h]; exact hx l h

private theorem replace_nn {j : B} {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l)
    (l : B) : 0 ≤ Function.update x j 0 l := by
  by_cases h : l = j
  · simp [h]
  · rw [Function.update_of_ne h]; exact (hx l h).le

private theorem base_labels (st : B → B) (m : ℕ) :
    OF cs χ st m = vs (vO cs χ st m) := by
  ext v
  unfold OF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l, -, rfl⟩; exact mem_vs _ l
  · intro h; obtain ⟨l, rfl⟩ := vs_mem h; exact ⟨l, Finset.mem_univ l, rfl⟩

-- Both kinds of sectors use the same two-ray expansion.
include hM hst hm2 in
private theorem rays {b b' : B → Cl} {x θ c d : B → ℝ}
    (h : ∀ l, rp (θ l) (ω l) = c l • rv χ m false (b l) + d l • rv χ m true (b' l)) :
    pC M x θ = ∑ l, (x l * c l) • (PP).r1 (b l) + ∑ l, (x l * d l) • (PP).r2 (b' l) := by
  unfold pC
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [h l, smul_add, smul_smul, smul_smul]; rfl

include hM hst hm2 in
private theorem diagonal_chart {b : B → Cl} (hA : vs b ∈ (PP).F) (hL : Lst (vs b) b) {x θ c d : B → ℝ} (hx : ∀ l, 0 ≤ x l) (hc : ∀ l, 0 ≤ c l) (hd : ∀ l, 0 ≤ d l) (h : ∀ l, rp (θ l) (ω l) = c l • rv χ m false (b l) + d l • rv χ m true (b l)) :
    AtC χ st m (vs b) b (pC M x θ) fun l => x l * (c l + d l * Complex.I) := by
  obtain ⟨d1, d2, d3⟩ := diag (P := PP) hA hL.1 (fun v => (hL.2 v).trans ⟨fun ⟨l, h⟩ => ⟨l, h.symm⟩, fun ⟨l, h⟩ => ⟨l, h.symm⟩⟩) (fun l => x l * c l) (fun l => x l * d l) (fun l => mul_nonneg (hx l) (hc l)) fun l => mul_nonneg (hx l) (hd l)
  rw [← rays hM χ hm2 hst (x := x) h] at d1 d2 d3
  refine ⟨by rw [Stc_eq hM χ hm2 hst]; exact ⟨_, d1⟩, fun l => ?_⟩
  rw [QU_eq hM χ hm2 hst]
  unfold PM.QA
  rw [d2, d3]; push_cast; ring

include hM hst hm2 in
private theorem linked_chart {b b' : B → Cl} (hl : (PP).lk (vs b) (vs b')) (hL : Lst (vs b) b) (hL' : Lst (vs b') b') {x θ c d : B → ℝ} (hx : ∀ l, 0 ≤ x l) (hc : ∀ l, 0 ≤ c l) (hd : ∀ l, 0 ≤ d l) (h : ∀ l, rp (θ l) (ω l) = c l • rv χ m false (b l) + d l • rv χ m true (b' l)) :
    pC M x θ ∈ Stc χ st m (vs b) := by
  have := lk_mem (P := PP) hl hL.1 hL.2 hL'.1 hL'.2 (fun l => x l * c l) (fun l => x l * d l) (fun l => mul_nonneg (hx l) (hc l)) fun l => mul_nonneg (hx l) (hd l)
  rw [Stc_eq hM χ hm2 hst, rays hM χ hm2 hst h]
  exact this

-- On either side of a ray the sector is diagonal or linked. The order
-- interchanges when we reverse the direction of rotation.
include hM hst hm2 in
private theorem path_sector (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 ≤ x l) {p : ℕ} (hp : p ≤ nQ m σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) m) (h1 : 2 * p - 1 ≤ s) (h2 : s ≤ 2 * p + 1) : ZQ χ m σ x s ∈ Stc χ st m (vs (bQ χ st m σ p)) := by
  have hp1 : p + 1 ≤ m := by unfold nQ at hp; split_ifs at hp <;> omega
  obtain ⟨⟨f1, f2, f3, f4⟩, f5, -⟩ := b_step hM χ hm2 hst σ hp1
  have b0 : FUSSRAY.bt false = 0 := rfl
  have b1 : FUSSRAY.bt true = 1 := rfl
  unfold ZQ
  cases σ
  · by_cases h : 2 * (p : ℝ) ≤ s
    · obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-(m : ℤ) + 2 * p) (t := s - 2 * p) (by linarith) (by linarith)
      refine (diagonal_chart hM χ hm2 hst f1 f2 hx (c := fun l => if χ.colour l = true then c else 1) (d := fun l => if χ.colour l = true then d else 0) (fun l => by split_ifs; exacts [c0, zero_le_one]) (fun l => by split_ifs; exacts [d0, le_rfl]) fun l => ?_).1
      rw [ray_b hM χ hm2 hst false (by omega), ray_b hM χ hm2 hst false (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [rp_phv]; simp
      · rw [add_zero, ← hcd]; congr 2; push_cast; ring
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := by
        rcases Nat.eq_zero_or_pos p with rfl | h0
        · exact absurd (by simpa using hs.1) h
        · exact ⟨p - 1, by omega⟩
      push_cast at h h1 h2
      obtain ⟨⟨k1, k2, k3, k4⟩, k5, -⟩ := b_step hM χ hm2 hst false (p := q) (by omega)
      obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-(m : ℤ) + 2 * q + 1) (t := s - (2 * q + 1)) (by linarith) (by linarith)
      refine linked_chart hM χ hm2 hst (by simpa using k5) k4 k2 hx (c := fun l => if χ.colour l = true then d else 1) (d := fun l => if χ.colour l = true then c else 0) (fun l => by split_ifs; exacts [d0, zero_le_one]) (fun l => by split_ifs; exacts [c0, le_rfl]) fun l => ?_
      rw [ray_b hM χ hm2 hst false (by omega), ray_b hM χ hm2 hst false (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [rp_phv]; simp
      · rw [add_comm (d • _)]
        have := hcd (ω l)
        rw [show -(m : ℤ) + 2 * ((q + 1 : ℕ) : ℤ) + 0 = -(m : ℤ) + 2 * q + 1 + 1 by push_cast; ring, ← this]; congr 2; push_cast; ring
  · by_cases h : s ≤ 2 * (p : ℝ)
    · obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-2 * (p : ℤ)) (t := 2 * p - s) (by linarith) (by linarith)
      refine (diagonal_chart hM χ hm2 hst f1 f2 hx (c := fun l => if χ.colour l = true then 1 else c) (d := fun l => if χ.colour l = true then 0 else d) (fun l => by split_ifs; exacts [zero_le_one, c0]) (fun l => by split_ifs; exacts [le_rfl, d0]) fun l => ?_).1
      rw [ray_b hM χ hm2 hst true (by omega), ray_b hM χ hm2 hst true (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [add_zero, ← hcd]; congr 2; push_cast; ring
      · rw [rp_phv]; simp
    · obtain ⟨c, d, c0, d0, hcd⟩ := conv χ m (-2 * (p : ℤ) - 1) (t := 2 * p + 1 - s) (by linarith) (by linarith)
      refine linked_chart hM χ hm2 hst (by simpa using f5) f2 f4 hx (c := fun l => if χ.colour l = true then 1 else d) (d := fun l => if χ.colour l = true then 0 else c) (fun l => by split_ifs; exacts [zero_le_one, d0]) (fun l => by split_ifs; exacts [le_rfl, c0]) fun l => ?_
      rw [ray_b hM χ hm2 hst true (by omega), ray_b hM χ hm2 hst true (by omega), b0, b1]
      unfold aQ
      cases hc : χ.colour l <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [add_comm (d • _)]
        have := hcd (ω l)
        rw [show -2 * ((p + 1 : ℕ) : ℤ) + 1 = -2 * (p : ℤ) - 1 by push_cast; ring, show -2 * (p : ℤ) + 0 = -2 * (p : ℤ) - 1 + 1 by ring, ← this]; congr 2; push_cast; ring
      · rw [rp_phv]; simp

private theorem moving (σ : Bool) (l : B) : l ∈ mvF χ σ ↔ χ.colour l = !σ := by
  simp [mvF]

-- All visits to a ray, including the two endpoints, have a single formula.
-- The offset d is 0 on the first ray and 1 on the second.
include hM hst hm2 in
private theorem ray_value (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 ≤ x l)
    {p : ℕ} (hp : p + 1 ≤ m) {s : ℝ} (d : ℕ) (hd : d ≤ 1)
    (hs : s = if σ = true then 2 * (p : ℝ) - d else 2 * (p : ℝ) + d) :
    AtC χ st m (vs (bQ χ st m σ p)) (bQ χ st m σ p) (ZQ χ m σ x s)
      fun l => x l * (if l ∈ mvF χ σ ∧ d = 1 then Complex.I else 1) := by
  obtain ⟨⟨hF, hL, -⟩, -⟩ := b_step hM χ hm2 hst σ hp
  have r := diagonal_chart hM χ hm2 hst hF hL hx
    (θ := fun l => al χ m * aQ χ m σ s l)
    (c := fun l => if l ∈ mvF χ σ ∧ d = 1 then 0 else 1)
    (d := fun l => if l ∈ mvF χ σ ∧ d = 1 then 1 else 0)
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) fun l => by
      rw [ray_b hM χ hm2 hst σ (by omega), ray_b hM χ hm2 hst σ (by omega),
          show FUSSRAY.bt false = 0 from rfl, show FUSSRAY.bt true = 1 from rfl, hs]
      unfold aQ
      simp only [moving]
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
        cases σ <;> cases hcol : χ.colour l <;>
        simp [rp_phv] <;> congr 2 <;> push_cast <;> ring
  refine ⟨r.1, fun l => (r.2 l).trans ?_⟩
  dsimp only; split_ifs <;> simp

include hM hst hm2 in
private theorem start_label (σ : Bool) : bQ χ st m σ 0 = vO cs χ st m := by
  funext l; unfold bQ
  have := vt_vp hM χ hm2 hst (i := l) (n₀ := 0) (n₁ := m) (by split_ifs <;> rfl)
  split_ifs
  · exact this.symm
  · rw [Nat.sub_zero]; exact this.symm

include hM hst hm2 in
private theorem start_chart (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 ≤ x l) :
    AtC χ st m (vs (vO cs χ st m)) (vO cs χ st m) (ZQ χ m σ x 0)
      fun l => (x l : ℂ) := by
  have h := ray_value hM χ hm2 hst σ hx (p := 0) (by omega) (s := 0) 0
    (by omega) (by simp)
  rw [start_label hM χ hm2 hst] at h
  simpa using h

private theorem path_target (σ : Bool) (y : B → ℝ) : ZQ χ m σ y m = chE χ m σ y := by
  unfold ZQ chE aQ
  cases σ <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [chP_pC]; congr 1; funext l; split_ifs <;> simp
  · rw [chZ_pC]; congr 1; funext l; split_ifs <;> rfl

include hM hst hm2 in
private theorem end_chart (σ : Bool) {y : B → ℝ} (hy : ∀ l, 0 < y l) :
    AtC χ st m (vs (bQ χ st m σ (nQ m σ))) (bQ χ st m σ (nQ m σ)) (chE χ m σ y)
      fun l => y l * (if l ∈ mvF χ σ ∧ m % 2 = 1 then Complex.I else 1) := by
  rw [← path_target]
  refine ray_value hM χ hm2 hst σ (fun l => (hy l).le) (p := nQ m σ) (s := m)
    (by unfold nQ; split_ifs <;> omega) (m % 2) (by omega) ?_
  split_ifs with h
  · have e : m + m % 2 = 2 * nQ m σ := by unfold nQ; rw [if_pos h]; omega
    have : (m : ℝ) + ((m % 2 : ℕ) : ℝ) = 2 * nQ m σ := by exact_mod_cast e
    linarith
  · exact_mod_cast (show m = 2 * nQ m σ + m % 2 by unfold nQ; rw [if_neg h]; omega)

-- Signs record the complete pairs of steps. The remaining step contributes i.
private theorem pair_sign (F : Finset B) (N : ℕ) (l : B) :
    (sgF F)^[N] (Pi.single l 1) = Pi.single l (if l ∈ F then (-1 : ℝ) ^ N else 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    unfold sgF
    by_cases hi : i = l
    · subst i
      simp only [Pi.single_eq_same]
      split_ifs <;> ring
    · simp [Pi.single_eq_of_ne hi]

private theorem chamber_phase (σ : Bool) (l : B) : (((if l ∈ mvF χ σ then (-1) ^ nQ m σ else 1 : ℝ) : ℂ)) * (if l ∈ mvF χ σ ∧ m % 2 = 1 then Complex.I else 1) = QCc χ m σ l := by
  unfold QCc nQ
  simp only [moving]
  have rem : (if m % 2 = 1 then Complex.I else 1) = Complex.I ^ (m % 2) := by
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with e | e <;> simp [e]
  have pairs (p : ℕ) : Complex.I ^ (2 * p) = (-1) ^ p := by rw [pow_mul, Complex.I_sq]
  cases σ <;> cases hc : χ.colour l <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, reduceCtorEq, true_and, false_and, ite_true, ite_false] <;> push_cast <;> try simp
  · have g (a : ℂ) : (if m % 2 = 1 then a * Complex.I else a) = a * (if m % 2 = 1 then Complex.I else 1) := by split_ifs <;> simp
    rw [g, rem, ← pairs, ← pow_add, Nat.div_add_mod]
  · have g (a : ℂ) : (if m % 2 = 1 then a * Complex.I else a) = a * (if m % 2 = 1 then Complex.I else 1) := by split_ifs <;> simp
    rw [g, rem]
    have e : Complex.I ^ m * Complex.I ^ (m % 2) = (-1) ^ ((m + 1) / 2) := by
      rw [← pow_add, show m + m % 2 = 2 * ((m + 1) / 2) by omega, pairs]
    rw [eq_comm]
    apply inv_eq_of_mul_eq_one_left
    calc
      _ = (-1 : ℂ) ^ ((m + 1) / 2) * (Complex.I ^ m * Complex.I ^ (m % 2)) := by ring
      _ = 1 := by rw [e, ← mul_pow]; norm_num

private theorem phase_value (hM : F16.IsIrreducible M) (σ : Bool) (y : B → ℝ) (l : B) : QC χ m σ (chE χ m σ y) l = QCc χ m σ l * y l := by
  unfold QC chE
  have e : ip M (simpleRoot l) (chP M y).1 = y l := Xc_chP hM χ l y
  cases σ <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [e]
  · unfold chZ; rw [← ROTCM.rotL_add, add_neg_cancel]
    have : ROTCM.rotL B 0 (chP M y) = chP M y := by rw [ROTCM.rotL_apply]; simp
    rw [this, e]

include hM hst hm2 in
theorem qc_path_new (σ : Bool) {x : B → ℝ} (hx : ∀ l, 0 < x l) :
    Continuous (fun t : ℝ => ZQ χ m σ x (t * m)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ZQ χ m σ x (t * m) ∈ CC χ m ∧ ¬ OnMir cs (ZQ χ m σ x (t * m))) ∧
    ZQ χ m σ x (0 * m) = ∑ l, x l • rv χ m false (vO cs χ st m l) ∧ Inn χ st m (OF cs χ st m) (ZQ χ m σ x (0 * m)) ∧ (∀ l, QU χ st m (OF cs χ st m) (ZQ χ m σ x (0 * m)) (vO cs χ st m l) = x l) ∧
    ZQ χ m σ x (1 * m) = chE χ m σ x ∧
    ∀ l, (∃ G, FCt χ st m (fun t => ZQ χ m σ x (t * m)) G ∧ G 0 =ᶠ[𝓝 (ZQ χ m σ x (0 * m))] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m l)) ∧
      ∀ G, FCt χ st m (fun t => ZQ χ m σ x (t * m)) G → (G 0 =ᶠ[𝓝 (ZQ χ m σ x (0 * m))] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m l)) →
        G 1 (chE χ m σ x) = QCc χ m σ l * x l ∧ ∀ᶠ z in 𝓝 (chE χ m σ x), ∀ y : B → ℝ, (∀ i, 0 < y i) → z = chE χ m σ y → G 1 z = QC χ m σ z l := by
  classical
  have hx' := fun l => (hx l).le
  have hal := al_pos χ m
  have hin := fun t (ht : t ∈ Icc (0 : ℝ) 1) => interval_mul (Nat.cast_nonneg m) ht
  have hZ : Continuous (ZQ χ m σ x) := pC_cont x fun l => by
    unfold aQ; split_ifs <;> fun_prop
  have hCC : ∀ s ∈ Icc (0 : ℝ) m, ZQ χ m σ x s ∈ CC χ m := fun s hs => by
    refine ⟨x, _, hx, fun l => ?_, rfl⟩
    have h1 : -m ≤ aQ χ m σ s l ∧ aQ χ m σ s l ≤ 0 := by unfold aQ; split_ifs <;> constructor <;> linarith [hs.1, hs.2]
    have h2 : -(Real.pi * m / ((m : ℝ) * χ.order + 2)) = PLZ5.al χ m * (-m) := by unfold PLZ5.al; ring
    rw [h2]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 hal.le, mul_nonpos_of_nonneg_of_nonpos hal.le h1.2⟩
  have hr : ∀ s ∈ Icc (0 : ℝ) m, ¬ OnMir cs (ZQ χ m σ x s) :=
    fun s hs => cc_reg hM χ (by omega) (hCC s hs)
  have b00 := start_label hM χ hm2 hst σ
  have hN1 : nQ m σ + 1 ≤ m := by unfold nQ; split_ifs <;> omega
  have hFL : ∀ p ≤ nQ m σ, vs (bQ χ st m σ p) ∈ (PP).F ∧ Lst (vs (bQ χ st m σ p)) (bQ χ st m σ p) := fun p hp => by
    obtain ⟨⟨f1, f2, -⟩, -⟩ := b_step hM χ hm2 hst σ (p := p) (by omega); exact ⟨f1, f2⟩
  have a := start_chart hM χ hm2 hst σ hx'
  have eO := base_labels χ st m
  have hInn : Inn χ st m (OF cs χ st m) (ZQ χ m σ x 0) :=
    inn_of hM χ hm2 hst fun l => by
      rw [← QU_re' χ st m (vs (vO cs χ st m)), a.2 l, Complex.ofReal_re]
      exact hx l
  have h00 : (0 : ℝ) * m = 0 := zero_mul _
  have h11 : (1 : ℝ) * m = m := one_mul _
  rw [h00, h11, path_target]
  refine ⟨hZ.comp (by fun_prop), fun t ht => ⟨hCC _ (hin t ht), hr _ (hin t ht)⟩,
    ?_, hInn, by rw [eO]; exact a.2, rfl, fun l => ⟨?_, fun G hG hG0 => ?_⟩⟩
  · unfold ZQ pC
    refine Finset.sum_congr rfl fun l _ => ?_
    refine congrArg (fun v : V × V => x l • v) ?_
    rw [← b00, ray_b hM χ hm2 hst σ (Nat.zero_le _), rp_phv,
        show FUSSRAY.bt false = 0 from rfl]
    unfold aQ
    congr 2 <;> split_ifs <;> first | (push_cast; ring1) | (simp_all; done) | (simp_all; ring1)
  · have hfl := inn_fl hM χ hm2 hst hInn (mem_OF χ l)
    obtain ⟨G, hG, e⟩ := fct_ex hM χ hm2 hst (γ := fun t => ZQ χ m σ x (t * m))
      (hZ.comp (by fun_prop)).continuousOn (fun t ht => hr _ (hin t ht)) (by rw [h00]; exact hfl)
    exact ⟨G, hG, by rw [e]⟩
  · have hT0 : RpC χ st m (vs (bQ χ st m σ 0)) (bQ χ st m σ 0) (Pi.single l 1)
        (ZQ χ m σ x 0) (G 0) := by
      rw [b00]
      unfold RpC
      filter_upwards [hG0] with z hz _
      rw [hz, eO, basis_eval l (fun i => QU χ st m (vs (vO cs χ st m)) z (vO cs χ st m i))]
    have key := trk hM χ hm2 hst (N := nQ m σ) (F := mvF χ σ)
      (by unfold nQ; split_ifs <;> omega) hFL hZ hr
      (fun p hp s hs h1 h2 => path_sector hM χ hm2 hst σ hx' hp hs h1 h2)
      (fun p hp g hg T hT => by
        have hs : 2 * (p : ℝ) + 1 ≤ m := by
          exact_mod_cast (show 2 * p + 1 ≤ m by unfold nQ at hp; split_ifs at hp <;> omega)
        refine (b_step hM χ hm2 hst σ (p := p) (by omega)).2.2 _
          (hr _ ⟨by positivity, hs⟩) (fun c hc => ?_) g hg T hT
        have hc' : c ≤ nQ m σ := by rw [hc]; split_ifs <;> omega
        have hwall := ray_value hM χ hm2 hst σ hx' (p := c) (by omega)
          (s := 2 * p + 1) 1 le_rfl (by rw [hc]; split_ifs <;> push_cast <;> ring)
        refine ⟨hwall.1, fun k hk => ⟨?_, ?_⟩⟩
        · rw [← QU_re' χ st m (vs (bQ χ st m σ c)), hwall.2 k]; simp [hk]
        · rw [hwall.2 k]; simpa [hk] using hx k)
      hG hT0 (nQ m σ) le_rfl 1 (Set.right_mem_Icc.2 zero_le_one)
      (by rw [h11]
          have e : 2 * (nQ m σ : ℝ) ≤ m + 1 := by
            exact_mod_cast (show 2 * nQ m σ ≤ m + 1 by unfold nQ; split_ifs <;> omega)
          linarith)
      (by rw [h11]
          exact_mod_cast (show m ≤ 2 * nQ m σ + 1 by unfold nQ; split_ifs <;> omega))
    rw [h11, path_target, pair_sign] at key
    have fin : ∀ᶠ z in 𝓝 (chE χ m σ x), ∀ y : B → ℝ, (∀ i, 0 < y i) →
        z = chE χ m σ y → G 1 z = QC χ m σ z l := by
      unfold RpC at key
      filter_upwards [key] with z hz y hy e
      subst e
      obtain ⟨c1, c2⟩ := end_chart hM χ hm2 hst σ hy
      rw [hz c1, phase_value χ hM, Finset.sum_eq_single l
        (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
        (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, c2 l, ← chamber_phase]
      ring
    exact ⟨(fin.self_of_nhds x hx rfl).trans (phase_value χ hM σ x l), fin⟩

-- With every other coordinate positive, the square of the moving coordinate
-- detects the entire mirror locus, even when the star is not unique.
include hM hst hm2 in
private theorem regular_star {j : B} {z : V × V}
    (hpos : ∀ l, l ≠ j → 0 < psiV χ st m z (vO cs χ st m l))
    {b : B → Cl} (hl : Lst (vs b) b) (hfix : ∀ l, l ≠ j → b l = vO cs χ st m l)
    (hz : z ∈ Stc χ st m (vs b)) (hn : QU χ st m (vs b) z (b j) ≠ 0) :
    ¬ OnMir cs z := by
  intro hon
  obtain ⟨-, -, -, -, mirrors, -⟩ := flat3 hM χ hm2 hst
  obtain ⟨A, hA, v, hv, hr, hi⟩ := (mirrors z).1 hon
  obtain ⟨a, ha, ea⟩ := PLZ5.ins hM χ hm2 hst hpos hz
  obtain ⟨a', ha', ea'⟩ := PLZ5.ins hM χ hm2 hst hpos hA
  have hj : b j = a := by
    have h := hl.mem j
    rw [ea] at h
    refine (Finset.mem_insert.1 h).resolve_right fun h' => ?_
    obtain ⟨l, hlj, e⟩ := (PLZ5.mem_Dj hM χ hm2 hst).1 h'
    exact hlj (hl.1 ((hfix l hlj).trans e))
  have hv' : v = a' := by
    rw [ea'] at hv
    refine (Finset.mem_insert.1 hv).resolve_right fun h => ?_
    obtain ⟨l, hlj, e⟩ := (PLZ5.mem_Dj hM χ hm2 hst).1 h
    exact (hpos l hlj).ne' (by rw [e]; exact hr)
  have zero : QU χ st m A z v = 0 := Complex.ext (by rw [QU_re', hr]; rfl) (by rw [hi]; rfl)
  rw [ea, hj] at hn
  rw [ea] at hz
  rw [ea', hv'] at zero
  rw [ea'] at hA
  have eq := PLZ5.sq_eq hM χ hm2 hst hpos ha ha' hz hA
  exact pow_ne_zero 2 hn (eq.symm.trans (by rw [zero]; norm_num))

-- There is exactly one shear in the ring. All other changes only negate
-- the coefficient of the moving vertex.
include hM hst hm2 in
private theorem cross_coeff (j : B) (T : B → ℝ) (p : ℕ) :
    (fun l => if l = j then
      ∑ e ∈ Finset.univ.erase j, TO χ m j T p e * cR cs χ st m j p (lR cs χ st m j p e)
        - TO χ m j T p j else TO χ m j T p l) = TO χ m j T (p + 1) := by
  funext l
  by_cases h : l = j
  · subst l
    rw [if_pos rfl]
    have shear : ∑ e ∈ Finset.univ.erase j,
        TO χ m j T p e * cR cs χ st m j p (lR cs χ st m j p e) =
        if p = p0 χ m j then ∑ e ∈ Finset.univ.erase j, T e * Gam M e j else 0 := by
      by_cases hp : p = p0 χ m j
      · rw [if_pos hp]
        refine Finset.sum_congr rfl fun e he => ?_
        have he' := (Finset.mem_erase.1 he).1
        unfold p0 at hp
        unfold lR TO
        rw [if_neg he', if_neg he', cR_at hM χ hm2 hst, if_pos hp]
      · rw [if_neg hp]
        refine Finset.sum_eq_zero fun e he => ?_
        unfold p0 at hp
        unfold lR
        rw [if_neg (Finset.mem_erase.1 he).1, cR_at hM χ hm2 hst, if_neg hp, mul_zero]
    rw [shear]
    unfold TO
    rw [if_pos rfl, if_pos rfl]
    rcases Nat.lt_trichotomy p (p0 χ m j) with k | k | k
    · rw [if_neg k.ne, if_pos (by omega), if_pos (by omega)]; ring
    · rw [if_pos k, if_pos (by omega), if_neg (by omega),
          show p + 1 + p0 χ m j + 1 = 2 * (p + 1) by omega, pow_mul]
      norm_num; ring
    · rw [if_neg k.ne', if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg h]; unfold TO; rw [if_neg h, if_neg h]

include hM hst hm2 in
private theorem fan_continuation (j : B) {x : B → ℝ} {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → V × V} (hγ : Continuous γ)
    (hat : ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) (γ φ) (wO χ m j x δ p φ))
    {E : ℝ} (h1 : 0 < E) (hr : ∀ φ ∈ Icc 0 E, ¬ OnMir cs (γ φ)) {G : ℝ → V × V → ℂ} (hG : FCt χ st m (fun t => γ (t * E)) G) {T : B → ℝ}
    (h0 : RpC χ st m (vs (vO cs χ st m)) (vO cs χ st m) T (γ 0) (G 0)) :
    ∀ p ≤ m + 1, ∀ t ∈ Icc (0 : ℝ) 1, p * Real.pi - Real.pi / 2 ≤ t * E → t * E ≤ p * Real.pi + Real.pi / 2 → RpC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) (TO χ m j T p) (γ (t * E)) (G t) := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨r1, r2, hF, r4⟩ := ringO hM χ hm2 hst j
  have hal : ∀ p l, l ≠ j → lR cs χ st m j p l = vO cs χ st m l := fun p l hl => by unfold lR; rw [ite_eq_right hl]
  have hq : ContinuousOn (fun t : ℝ => γ (t * E)) (Icc 0 1) := (hγ.comp (by fun_prop)).continuousOn
  have hin := fun t (ht : t ∈ Icc (0 : ℝ) 1) => interval_mul h1.le ht
  intro p
  induction p with
  | zero =>
    intro _ t ht a1 a2
    have e : TO χ m j T 0 = T := by
      funext l; unfold TO; split_ifs with h h'
      · rw [h]; simp
      · exact absurd (Nat.zero_le _) h'
      · rfl
    rw [e, r1]
    have hF0 := hF 0 (Nat.zero_le _); rw [r1] at hF0
    refine rp_star hM χ hm2 hst hF0.1 hF0.2 hq (fun t ht => hr _ (hin t ht)) hG le_rfl ht.2 ht.1 (fun s hs => ?_) (by rw [zero_mul]; exact h0) t (Set.right_mem_Icc.2 ht.1)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have := (hat 0 (Nat.zero_le _) (s * E) (by push_cast; linarith [(hin s hs').1]) (by have := mul_le_mul_of_nonneg_right hs.2 h1.le; linarith)).1
    rwa [r1] at this
  | succ p ih =>
    intro hp t ht a1 a2
    push_cast at a1 a2
    have hp' : p ≤ m := by omega
    have hpr : (p : ℝ) ≤ m := by exact_mod_cast hp'
    let u : ℝ := (p * Real.pi + Real.pi / 2) / E
    have hu : u * E = p * Real.pi + Real.pi / 2 := div_mul_cancel₀ _ h1.ne'
    have hu0 : 0 ≤ u := by positivity
    have hut : u ≤ t := (div_le_iff₀ h1).2 (by linarith)
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hut.trans ht.2⟩
    have k1 := ih (by omega) u huI (by rw [hu]; linarith) hu.le
    have k2 := hat p (by omega) (u * E) (by rw [hu]; linarith) hu.le
    have ef : ff m (u * E) = p * Real.pi + Real.pi / 2 := by rw [hu]; exact min_eq_left (by nlinarith)
    have ek : wO χ m j x δ p (u * E) j = δ * Complex.I := by
      unfold wO; rw [ite_eq_left rfl, ef, exp_b]; rw [show (-1 : ℂ) ^ p * (δ * ((-1) ^ p * Complex.I)) = ((-1) ^ p * (-1) ^ p) * (δ * Complex.I) by ring, ← mul_pow]; norm_num
    have k3 := rp_wall hM χ hm2 hst (hF p (by omega)).1 (hF (p + 1) hp).1 (hF p (by omega)).2 (hF (p + 1) hp).2 (j := j) (fun l hl => by rw [hal _ l hl, hal _ l hl]) (r4 p hp') (hr _ (hin u huI)) k2.1 (by rw [← QU_re' χ st m (vs (lR cs χ st m j p)), k2.2 j, ek]; simp) (by rw [k2.2 j, ek]; simpa using hδ) (hG u huI).1 k1
    rw [cross_coeff hM χ hm2 hst] at k3
    refine rp_star hM χ hm2 hst (hF (p + 1) hp).1 (hF (p + 1) hp).2 hq (fun t ht => hr _ (hin t ht)) hG hu0 ht.2 hut (fun s hs => ?_) k3 t (Set.right_mem_Icc.2 hut)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans hs.1, hs.2.trans ht.2⟩
    have m1 := mul_le_mul_of_nonneg_right hs.1 h1.le
    have m2 := mul_le_mul_of_nonneg_right hs.2 h1.le
    exact (hat (p + 1) hp _ (by push_cast; linarith) (by push_cast; linarith)).1

-- Pair the transported covector with the actual fan coordinates. The two
-- shear terms cancel on the turn. They also vanish on the closing segment
-- for a covector supported at j.
private theorem pairing (j : B) (x : B → ℝ) (δ : ℝ) (T : B → ℝ) (p : ℕ) (φ : ℝ)
    (h : φ ≤ (m + 1) * Real.pi ∨ ∀ l, l ≠ j → T l = 0) :
    ∑ l, (TO χ m j T p l : ℂ) * wO χ m j x δ p φ l =
      T j * (δ * Complex.exp (ff m φ * Complex.I)) +
        ∑ l ∈ Finset.univ.erase j, (T l : ℂ) * x l := by
  let z : ℂ := δ * Complex.exp (ff m φ * Complex.I)
  have sign : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have outside : ∀ l ∈ Finset.univ.erase j, (TO χ m j T p l : ℂ) * wO χ m j x δ p φ l =
      (T l : ℂ) * x l + (if p ≤ p0 χ m j then 0 else
        (T l * Gam M l j : ℂ) * ((-1) ^ p0 χ m j * z)) := by
    intro l hl
    have hlj := (Finset.mem_erase.1 hl).1
    unfold TO wO
    rw [if_neg hlj, if_neg hlj]
    rcases h with ht | hT
    · have one : nu m φ = 1 := by unfold nu; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [one]; unfold z; split_ifs <;> push_cast <;> ring
    · simp [hT l hlj]
  rw [Finset.sum_congr rfl outside, Finset.sum_add_distrib]
  unfold TO wO
  rw [ite_eq_left rfl, ite_eq_left rfl]
  split_ifs
  · push_cast
    rw [Finset.sum_const_zero]
    linear_combination (T j * (δ * Complex.exp (ff m φ * Complex.I)) : ℂ) * sign
  · rw [← Finset.sum_mul]
    push_cast
    rw [show p + p0 χ m j + 1 = p + (p0 χ m j + 1) by ring, pow_add, pow_succ]
    unfold z
    linear_combination (T j * (δ * Complex.exp (ff m φ * Complex.I)) - (-1) ^ p0 χ m j *
      (∑ e ∈ Finset.univ.erase j, (T e : ℂ) * (Gam M e j : ℂ)) * (δ * Complex.exp (ff m φ * Complex.I)) : ℂ) * sign

include hM hst hm2 in
theorem loopO_new (j : B) {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) {z0 : V × V} (hz0 : AtC χ st m (vs (vO cs χ st m)) (vO cs χ st m) z0 fun l => (Function.update x j 0 l : ℝ)) {U : Set (V × V)} (hU : U ∈ 𝓝 z0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z1, AtC χ st m (vs (vO cs χ st m)) (vO cs χ st m) z1 (fun l => (Function.update x j δ l : ℝ)) → ∃ γ : ℝ → V × V, Continuous γ ∧ γ 0 = z1 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) z1 ∧
      (∀ φ ∈ Icc 0 ((m + 1) * Real.pi + 1), ¬ OnMir cs (γ φ) ∧ γ φ ∈ U) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧ (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
      ∀ G, FCt χ st m (fun t => γ (t * ((m + 1) * Real.pi + 1))) G → ∀ T : B → ℝ, (G 0 =ᶠ[𝓝 z1] fun z => ∑ l, (T l : ℂ) * QU χ st m (OF cs χ st m) z (vO cs χ st m l)) →
        ((∀ t ∈ Icc (0 : ℝ) 1, t * ((m + 1) * Real.pi + 1) ≤ (m + 1) * Real.pi → G t (γ (t * ((m + 1) * Real.pi + 1))) = T j * (δ * Complex.exp ((t * ((m + 1) * Real.pi + 1) : ℝ) * Complex.I)) + ∑ l ∈ Finset.univ.erase j, (T l : ℂ) * x l) ∧
          ((∀ l, l ≠ j → T l = 0) → ∀ t ∈ Icc (0 : ℝ) 1, G t (γ (t * ((m + 1) * Real.pi + 1))) = T j * (δ * Complex.exp (ff m (t * ((m + 1) * Real.pi + 1)) * Complex.I)))) ∧
        ∀ᶠ z in 𝓝 z1, G 1 (FUSSRAY.wL cs (cs.simple j) z) = ∑ l, (TO χ m j T (m + 1) l : ℂ) * QU χ st m (OF cs χ st m) z (vO cs χ st m l) := by
  classical
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hP0 : 0 < (m + 1) * Real.pi := by positivity
  obtain ⟨-, r2, hF, -⟩ := ringO hM χ hm2 hst j
  have eO := base_labels χ st m
  have window : ∀ φ ∈ Icc (0 : ℝ) ((m + 1) * Real.pi + 1),
      ∃ p ≤ m + 1, p * Real.pi - Real.pi / 2 ≤ φ ∧ φ ≤ p * Real.pi + Real.pi / 2 :=
    fun φ hφ => PLZ5.win_ex hφ.1 (hφ.2.trans (by push_cast; linarith))
  have hal : ∀ p l, l ≠ j → lR cs χ st m j p l = vO cs χ st m l := fun p l hl => by unfold lR; rw [ite_eq_right hl]
  have hsm : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ l ∈ Finset.univ.erase j, (1 + |Gam M l j|) * δ < x l) ∧ 0 < δ := by
    refine Filter.Eventually.and ((Finset.eventually_all _).2 fun l hl => ?_) self_mem_nhdsWithin
    have : Continuous fun δ : ℝ => (1 + |Gam M l j|) * δ := by fun_prop
    have h1 := this.tendsto 0; rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (hx l (Finset.mem_erase.1 hl).1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [walkO hM χ hm2 hst j hx hz0 hU, hsm] with δ hw hδ z1 hz1
  obtain ⟨hd, hδ⟩ := hδ
  obtain ⟨γ, g1, g2, g3, g4⟩ := hw z1 hz1
  -- The O(δ) estimate is uniform in the fan and in the closing segment.
  have positive : ∀ p φ l, l ≠ j → 0 < (wO χ m j x δ p φ l).re := by
    intro p φ l hl
    have k := wO_near χ (m := m) (j := j) (x := x) (δ := δ) p φ l
    rw [Function.update_of_ne hl, abs_of_pos hδ] at k
    have k1 := (Complex.abs_re_le_norm _).trans_lt (k.trans_lt (hd l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)))
    rw [Complex.sub_re, Complex.ofReal_re] at k1
    have := (abs_lt.1 k1).1; linarith
  have good : ∀ φ ∈ Icc 0 ((m + 1) * Real.pi + 1),
      (¬ OnMir cs (γ φ) ∧ γ φ ∈ U) ∧ ∀ l, l ≠ j → 0 < psiV χ st m (γ φ) (vO cs χ st m l) := by
    intro φ hφ
    obtain ⟨p, hp, h1, h2⟩ := window φ hφ
    obtain ⟨⟨hs, hw⟩, hu⟩ := g4 p hp φ h1 h2
    have pos : ∀ l, l ≠ j → 0 < psiV χ st m (γ φ) (vO cs χ st m l) := fun l hl => by
      rw [← hal p l hl, ← QU_re' χ st m (vs (lR cs χ st m j p)), hw l]
      exact positive p φ l hl
    refine ⟨⟨regular_star hM χ hm2 hst pos (hF p hp).2 (hal p) hs ?_, hu⟩, pos⟩
    rw [hw j]
    unfold wO
    rw [if_pos rfl]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') (Complex.exp_ne_zero _))
  have hreg := fun φ hφ => (good φ hφ).1.1
  have hI1 : Inn χ st m (OF cs χ st m) z1 := inn_of hM χ hm2 hst fun l => by
    rw [← QU_re' χ st m (vs (vO cs χ st m)), hz1.2 l, Complex.ofReal_re]
    exact replace_pos hx hδ l
  -- The closing segment is straight in the reflected chart.
  have hI : ∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ)) := fun φ hφ => by
    have a1 : ((m + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 2 ≤ φ := by push_cast; linarith [hφ.1]
    have a2 : φ ≤ ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by push_cast; linarith [hφ.2]
    have h1 := (g4 (m + 1) le_rfl φ a1 a2).1
    refine inn_of hM χ hm2 hst fun l => ?_
    obtain ⟨e1, e2⟩ := stc_W hM χ hm2 hst (cs.simple j) h1.1
    have ss : ∀ u : Cl, Wa cs (cs.simple j) (Wa cs (cs.simple j) u) = u := fun u => by
      have := CONFN.Wa_inv (cs := cs) (cs.simple j) u; rwa [cs.inv_simple] at this
    have e3 := e2 _ (mem_vs _ l)
    rw [r2, ss] at e3
    have h3 : QU χ st m (vs (lR cs χ st m j (m + 1))) (γ φ) (Wa cs (cs.simple j) (vO cs χ st m l)) = wO χ m j x δ (m + 1) φ l := by rw [← r2]; exact h1.2 l
    have e4 := congrArg Complex.re (e3.trans h3)
    rw [QU_re'] at e4; rw [e4]
    by_cases hl : l = j
    · subst hl; unfold wO; rw [ite_eq_left rfl]
      have ef : ff m φ = ((m + 1 : ℕ) : ℝ) * Real.pi := by unfold ff; rw [min_eq_right hφ.1]; push_cast; ring
      have : Complex.exp ((ff m φ : ℂ) * Complex.I) = (-1) ^ (m + 1) := by
        rw [ef]; push_cast; rw [mul_assoc, show ((m : ℂ) + 1) * (Real.pi * Complex.I) = ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [this, show (-1 : ℂ) ^ (m + 1) * (δ * ((-1) ^ (m + 1))) = ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * δ by ring, ← mul_pow]; norm_num; exact hδ
    · exact positive _ _ _ hl
  have val : ∀ E, 0 < E → E ≤ (m + 1) * Real.pi + 1 → ∀ G, FCt χ st m (fun t => γ (t * E)) G → ∀ T : B → ℝ, (G 0 =ᶠ[𝓝 z1] fun z => ∑ l, (T l : ℂ) * QU χ st m (OF cs χ st m) z (vO cs χ st m l)) →
      (∀ p ≤ m + 1, ∀ t ∈ Icc (0 : ℝ) 1, p * Real.pi - Real.pi / 2 ≤ t * E → t * E ≤ p * Real.pi + Real.pi / 2 → RpC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) (TO χ m j T p) (γ (t * E)) (G t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t * E ≤ (m + 1) * Real.pi → G t (γ (t * E)) = T j * (δ * Complex.exp ((t * E : ℝ) * Complex.I)) + ∑ l ∈ Finset.univ.erase j, (T l : ℂ) * x l) ∧
        ((∀ l, l ≠ j → T l = 0) → ∀ t ∈ Icc (0 : ℝ) 1, G t (γ (t * E)) = T j * (δ * Complex.exp (ff m (t * E) * Complex.I))) := fun E hE hE' G hG T hT => by
    have k := fan_continuation hM χ hm2 hst j hδ g1 (fun p hp φ a1 a2 => (g4 p hp φ a1 a2).1) hE (fun φ hφ => hreg φ ⟨hφ.1, hφ.2.trans hE'⟩) hG (T := T) (by
      rw [g2]; unfold RpC; filter_upwards [hT] with z hz _; rw [hz, eO])
    have hev : ∀ t ∈ Icc (0 : ℝ) 1, (t * E ≤ (m + 1) * Real.pi ∨ ∀ l, l ≠ j → T l = 0) →
        G t (γ (t * E)) = T j * (δ * Complex.exp (ff m (t * E) * Complex.I)) +
          ∑ l ∈ Finset.univ.erase j, (T l : ℂ) * x l := by
      intro t ht hor
      have ht' := interval_mul hE.le ht
      obtain ⟨p, hp, h1, h2⟩ := window (t * E) ⟨ht'.1, ht'.2.trans hE'⟩
      obtain ⟨hs, hw⟩ := (g4 p hp _ h1 h2).1
      rw [(k p hp t ht h1 h2).self_of_nhds hs, ← pairing χ j x δ T p (t * E) hor]
      exact Finset.sum_congr rfl fun l _ => by rw [hw l]
    refine ⟨k, fun t ht he => ?_, fun ht0 t ht => ?_⟩
    · rw [hev t ht (.inl he), show ff m (t * E) = t * E from min_eq_left he]
    · rw [hev t ht (.inr ht0), Finset.sum_eq_zero (fun l hl => by
        rw [ht0 l (Finset.mem_erase.1 hl).1]; simp), add_zero]
  refine ⟨γ, g1, g2, g3, fun φ hφ => (good φ hφ).1, ?_, hI,
    fun G hG T hT => ⟨(val _ (by positivity) le_rfl G hG T hT).2, ?_⟩⟩
  · have hin := fun t (ht : t ∈ Icc (0 : ℝ) 1) => interval_mul hP0.le ht
    have hin' : ∀ t ∈ Icc (0 : ℝ) 1, t * ((m + 1) * Real.pi) ∈ Icc 0 ((m + 1) * Real.pi + 1) := fun t ht => ⟨(hin t ht).1, (hin t ht).2.trans (by linarith)⟩
    have hc : ContinuousOn (fun t : ℝ => γ (t * ((m + 1) * Real.pi))) (Icc 0 1) := (g1.comp (by fun_prop)).continuousOn
    have e0 : γ (0 * ((m + 1) * Real.pi)) = z1 := by rw [zero_mul, g2]
    refine ⟨hc, fun t ht => hreg _ (hin' t ht), fun t ht => (good _ (hin' t ht)).2,
      by rw [e0]; exact hI1, fun k => ?_, by rw [one_mul]; exact hI _ ⟨le_rfl, by linarith⟩⟩
    have hfl := inn_fl hM χ hm2 hst hI1 (mem_OF χ k)
    obtain ⟨G, G1, G2⟩ := fct_ex hM χ hm2 hst hc (fun t ht => hreg _ (hin' t ht))
      (by rw [e0]; exact hfl)
    refine ⟨G, G1, by rw [G2], fun t ht => ?_⟩
    have h1 := (val _ hP0 (by linarith) G G1 (Pi.single k 1) (by
      rw [G2]
      exact Eventually.of_forall fun z =>
        (basis_eval k fun l => QU χ st m (OF cs χ st m) z (vO cs χ st m l)).symm)).2.1 t ht (hin t ht).2
    rw [h1, e0, eO, hz1.2 k]
    beta_reduce
    by_cases hk : k = j
    · subst hk
      rw [ite_eq_left rfl, Function.update_self, Pi.single_eq_same, Finset.sum_eq_zero fun l hl => by rw [Pi.single_eq_of_ne (Finset.mem_erase.1 hl).1]; simp]
      rw [show Real.pi * (m + 1) * t = t * ((m + 1) * Real.pi) by ring]; push_cast; ring
    · rw [ite_eq_right hk, Function.update_of_ne hk, Pi.single_eq_of_ne (Ne.symm hk), Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl]; simp) fun h => absurd (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) h, Pi.single_eq_same]; simp
  -- Pull the last representation back by s_j to the starting star.
  · have k := (val _ (by positivity) le_rfl G hG T hT).1 (m + 1) le_rfl 1 (Set.right_mem_Icc.2 zero_le_one) (by push_cast; linarith) (by push_cast; linarith)
    rw [one_mul, g3] at k
    have hcW : Continuous fun z => FUSSRAY.wL cs (cs.simple j) z := wL_cont _
    have hst1 : ∀ᶠ z in 𝓝 z1, z ∈ Stc χ st m (vs (vO cs χ st m)) := by
      have h5 : ∀ᶠ z in 𝓝 z1, ∀ l, 0 < psiV χ st m z (vO cs χ st m l) := Filter.eventually_all.2 fun l => ((crd_all hM χ hm2 hst).1 _).continuousAt.eventually (lt_mem_nhds (hI1.2 _ (mem_OF χ l)))
      filter_upwards [h5] with z hz; rw [← eO]; exact (inn_of hM χ hm2 hst hz).1
    unfold RpC at k
    filter_upwards [hcW.continuousAt.eventually k, hst1] with z h1 h2
    obtain ⟨e1, e2⟩ := stc_W hM χ hm2 hst (cs.simple j) h2
    have e3 : WF cs (cs.simple j) (vs (vO cs χ st m)) = vs (lR cs χ st m j (m + 1)) := by
      ext v
      unfold WF
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨l, rfl⟩ := vs_mem hu
        rw [← r2 l]; exact mem_vs _ l
      · intro h; obtain ⟨l, rfl⟩ := vs_mem h
        exact ⟨_, mem_vs (vO cs χ st m) l, (r2 l).symm⟩
    rw [e3] at e1 e2
    rw [h1 e1, eO]
    exact Finset.sum_congr rfl fun l _ => by rw [r2, e2 _ (mem_vs _ l)]

-- Continuation is functorial for changes of parameter, linear in the
-- initial germ, and equivariant under the Weyl group.
private theorem along {χ : Bicolouring cs} {q r : ℝ → V × V} {G : ℝ → V × V → ℂ}
    (h : FCt χ st m q G) (f : ℝ → ℝ) (hf : Continuous f)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, q (f t) = r t) :
    FCt χ st m r (fun t => G (f t)) := by
  intro t ht
  have hc : ContinuousWithinAt f (Icc 0 1) t := hf.continuousWithinAt
  obtain ⟨hflat, hloc⟩ := h _ (hi t ht)
  refine ⟨by rw [← e t ht]; exact hflat, ?_⟩
  filter_upwards [(hc.tendsto_nhdsWithin hi).eventually hloc, self_mem_nhdsWithin] with s hs hmem
  rwa [← e s hmem]

private theorem combination {χ : Bicolouring cs} {q : ℝ → V × V} {G : B → ℝ → V × V → ℂ}
    (h : ∀ l, FCt χ st m q (G l)) (T : B → ℝ) :
    FCt χ st m q (fun t z => ∑ l, (T l : ℂ) * G l t z) := by
  intro t ht
  constructor
  · choose S hS using fun l => (h l t ht).1
    refine ⟨fun A a => ∑ l, T l * S l A a, ?_⟩
    filter_upwards [eventually_all.2 hS] with z hz A hA
    simp only [fun l => hz l A hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  · filter_upwards [eventually_all.2 fun l => (h l t ht).2] with s hs
    filter_upwards [eventually_all.2 hs] with z hz
    exact Finset.sum_congr rfl fun l _ => by rw [hz l]

include hM hst hm2 in
private theorem pull_along (w : W) {q : ℝ → V × V} {G : ℝ → V × V → ℂ}
    (h : FCt χ st m (fun t => FUSSRAY.wL cs w (q t)) G) :
    FCt χ st m q fun t z => G t (FUSSRAY.wL cs w z) := by
  classical
  intro t ht
  have hc : Continuous fun z => FUSSRAY.wL cs w z := wL_cont _
  obtain ⟨⟨T, hT⟩, hloc⟩ := h t ht
  constructor
  · refine ⟨fun A a => T (WF cs w A) (Wa cs w a), ?_⟩
    filter_upwards [hc.continuousAt.eventually hT] with z hz A hA
    obtain ⟨e1, e2⟩ := stc_W hM χ hm2 hst w hA
    rw [hz _ e1]; unfold WF
    rw [Finset.sum_image fun a _ b _ h => CONFN.Wa_inj (cs := cs) w h]
    exact Finset.sum_congr rfl fun a ha => by have := e2 a ha; unfold WF at this; rw [this]
  · filter_upwards [hloc] with t' h'
    exact hc.continuousAt.eventually h'

-- The final covector evaluated on the wall functions is exactly (mono).
private theorem monodromy_row (j k : B) (q : B → (B → ℂ) → ℂ) (z : B → ℂ) :
    ∑ l, (TO χ m j (Pi.single k 1) (m + 1) l : ℂ) * q l z = Tq χ m q j k z := by
  have eG : Z3Wall.Gam M j k = Gam M j k := by
    rw [gam_cos]; unfold Z3Wall.Gam
    first | rfl | (rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring)
  unfold Tq
  rw [eG]
  classical
  have hp : ¬ m + 1 ≤ p0 χ m j := by have := p0_le χ (m := m) j; omega
  have hs : (-1 : ℝ) ^ (m + 1 + p0 χ m j + 1) = if χ.colour j = true then 1 else (-1) ^ m := by
    unfold p0; split_ifs
    · rw [show m + 1 + m + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
    · rw [show m + 1 + 0 + 1 = m + 2 by ring, pow_add]; norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have other : ∀ l ∈ Finset.univ.erase j, (TO χ m j (Pi.single k 1) (m + 1) l : ℂ) * q l z =
      ((Pi.single k 1 : B → ℝ) l : ℂ) * q l z := fun l hl => by
    unfold TO; rw [if_neg (Finset.mem_erase.1 hl).1]
  rw [Finset.sum_congr rfl other]
  unfold TO
  rw [if_pos rfl, if_neg hp, hs]
  by_cases h : k = j
  · subst k
    rw [if_pos rfl, Pi.single_eq_same,
      Finset.sum_eq_zero (fun e he => by rw [Pi.single_eq_of_ne (Finset.mem_erase.1 he).1, zero_mul]),
      Finset.sum_eq_zero (fun e he => by rw [Pi.single_eq_of_ne (Finset.mem_erase.1 he).1]; simp)]
    push_cast; ring
  · have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨h, Finset.mem_univ k⟩
    rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h),
      Finset.sum_eq_single k (fun e _ he => by rw [Pi.single_eq_of_ne he, zero_mul]) (fun hn => absurd hk hn),
      Pi.single_eq_same, Finset.sum_eq_single k (fun e _ he => by rw [Pi.single_eq_of_ne he]; simp)
        (fun hn => absurd hk hn), Pi.single_eq_same, gam_symm j k]
    split_ifs <;> push_cast <;> ring

private theorem chamber_value {u : V × V → B → ℂ} {p : B → (B → ℂ) → ℂ}
    (hp : PNorm cs χ m u p) (z : V × V) (hz : Cham M z) (l : B) :
    QC χ m false z l = uS χ m l * p l (u z) := by
  have e : QCc χ m false l = uS χ m l := by unfold QCc uS; cases χ.colour l <;> simp
  unfold QC
  rw [e]; simp only [Bool.false_eq_true, ite_false]
  exact congrArg (uS χ m l * ·) (hp.val z hz l)

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

-- A germ of a transported flat function is fixed by its real chamber values.
include hM hst hm2 hH in
private theorem chamber_germ {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) {x : B → ℝ} (hx : ∀ l, 0 < x l) {g : V × V → ℂ} (hg : Fl χ st m (chP M x) g) (l : B)
    (h : ∀ᶠ z in 𝓝 (chE χ m false x), ∀ y : B → ℝ, (∀ i, 0 < y i) → z = chE χ m false y → g z = QC χ m false z l) : ∀ᶠ z in 𝓝 (chP M x), g z = uS χ m l * p l (uM Φ' z) := by
  have hCh := cham_of hM χ hx
  have eE : ∀ y, chE χ m false y = chP M y := fun y => by unfold chE; simp
  simp only [eE] at h
  set z := chP M x with hz
  obtain ⟨y, hy, e⟩ := (cham_re hM χ hm2 hst hH z).1 hCh
  have hty : re2c y ∈ tube M := OBEDGE.re2c_tube.2 hy
  have hr2 : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hreg : ∀ b ∈ roots cs, pr M b (re2c y) ≠ 0 := fun b hb => Z3Flat.nm_iff.1 (BOUNDM.good_tube cs χ m hM).2.2.1 _ hty b hb
  have ez : (uM Φ').symm (re2c y) = z := by rw [← e, Homeomorph.symm_apply_apply]
  have hzr : ¬ OnMir cs z := by rw [← ez]; exact (off_reg hM χ hm2 hst hH _).2 fun b => hreg b.1 ((CLSOL.mem_RR cs).1 b.2)
  have a2 := fl_sol hM χ hm2 hst hH hzr hg
  rw [e] at a2
  have hps : IsSolm cs χ m (p l) (re2c y) := (hp.bv l).1 _ hty
  have hH' : IsSolm cs χ m (fun w => uS χ m l * p l w + 0 * p l w) (re2c y) := (SOLM.isSol_lin cs χ m hps hps _ 0).1
  have k := real_id χ a2 hH' hreg (by
    have hoo : ∀ᶠ y' in 𝓝 y, y' ∈ oCh M := by
      filter_upwards [hr2.continuousAt.eventually (OBEDGE.isOpen_tube.mem_nhds hty)] with y' h using OBEDGE.re2c_tube.1 h
    have hcs := ((uM Φ').symm.continuous.comp hr2).continuousAt (x := y) |>.eventually (p := fun z' => ∀ y : B → ℝ, (∀ i, 0 < y i) → z' = chP M y → g z' = QC χ m false z' l) (by show ∀ᶠ z' in 𝓝 ((uM Φ').symm (re2c y)), _; rw [ez]; exact h)
    filter_upwards [hoo, hcs] with y' b1 b2
    have hC : Cham M ((uM Φ').symm (re2c y')) := (cham_re hM χ hm2 hst hH _).2 ⟨y', b1, Homeomorph.apply_symm_apply _ _⟩
    have := b2 _ (fun i => hC.2 i) (cham_chP hM χ hC)
    refine this.trans ?_
    refine (chamber_value χ hp _ hC l).trans ?_
    rw [Homeomorph.apply_symm_apply]; ring)
  have k' := ((uM Φ').continuous.continuousAt (x := z)).eventually (by rw [e]; exact k)
  filter_upwards [k'] with z' h
  rw [Homeomorph.symm_apply_apply] at h
  refine h.trans ?_; ring

include hM hst hm2 hH in
theorem loop_mono_new {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) (j : B) {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) {U : Set (V × V)} (hU : U ∈ 𝓝 (ZQ χ m false (Function.update x j 0) 0)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ γ : ℝ → V × V, γ 0 = ZQ χ m false (Function.update x j δ) 0 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) (γ 0) ∧ (∀ φ ∈ Icc 0 ((m + 1) * Real.pi + 1), γ φ ∈ U) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧
      (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
      ∀ c : ℝ → V × V, c = (fun t => lpC cs m j (fun s => ZQ χ m false (Function.update x j δ) (s * m)) γ (t * 3)) →
        Continuous c ∧ (∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (c t)) ∧ c 0 = chP M (Function.update x j δ) ∧ c 1 = FUSSRAY.wL cs (cs.simple j) (c 0) ∧
        ∀ k, (∃ G, FCt χ st m c G ∧ G 0 =ᶠ[𝓝 (c 0)] fun z => uS χ m k * p k (uM Φ' z)) ∧ ∀ G, FCt χ st m c G → (G 0 =ᶠ[𝓝 (c 0)] fun z => uS χ m k * p k (uM Φ' z)) →
          ∀ᶠ z in 𝓝 (c 0), G 1 (FUSSRAY.wL cs (cs.simple j) z) = Tq χ m (fun k z => uS χ m k * p k z) j k (uM Φ' z) := by
  classical
  have hpi := Real.pi_pos
  have hP : 0 < (m + 1) * Real.pi + 1 := by positivity
  have a0 := start_chart hM χ hm2 hst false (replace_nn hx)
  filter_upwards [loopO_new hM χ hm2 hst j hx a0 hU, self_mem_nhdsWithin] with δ hl hd
  have hδ : 0 < δ := hd
  set x' := Function.update x j δ with hx'
  have hxp : ∀ l, 0 < x' l := replace_pos hx hδ
  obtain ⟨γ, g1, g2, g3, g4, g5, g6, g7⟩ :=
    hl _ (start_chart hM χ hm2 hst false (fun l => (hxp l).le))
  obtain ⟨q1, q2, -, -, -, q6, q7⟩ := qc_path_new hM χ hm2 hst false hxp
  have eE : ∀ y, chE χ m false y = chP M y := fun y => by unfold chE; simp
  set κ : ℝ → V × V := fun s => ZQ χ m false x' (s * m) with hκ
  have k0 : κ 0 = ZQ χ m false x' 0 := by rw [hκ]; simp only [zero_mul]
  have k1 : κ 1 = chP M x' := by rw [← eE]; exact q6
  have q1 : Continuous κ := q1
  have hcW : Continuous fun z => FUSSRAY.wL cs (cs.simple j) z := wL_cont _
  have hss : ∀ z : V × V, FUSSRAY.wL cs (cs.simple j) (FUSSRAY.wL cs (cs.simple j) z) = z := fun z => by rw [← HOMEON.wL_mul', cs.simple_mul_simple_self, HOMEON.wL_one']
  have hmw : ∀ z : V × V, ¬ OnMir cs z → ¬ OnMir cs (FUSSRAY.wL cs (cs.simple j) z) := fun z hz h => hz (by
    obtain ⟨w, hw, h1⟩ := h
    refine ⟨cs.simple j * w * (cs.simple j)⁻¹, by obtain ⟨u, i, rfl⟩ := hw; exact ⟨cs.simple j * u, i, by group⟩, (mir_wL _ _).1 ?_⟩
    rw [cs.inv_simple, HOMEON.wL_mul', HOMEON.wL_mul', (mir_wL _ _).2 h1, hss])
  refine ⟨γ, g2, by rw [g3, g2], fun φ hφ => (g4 φ hφ).2, g5, g6, fun c hc => ?_⟩
  have c0 : ∀ t : ℝ, t ≤ 1 → lpC cs m j κ γ t = κ (1 - t) := fun t ht => by unfold lpC; rw [if_pos ht]
  have c1 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → lpC cs m j κ γ t = γ ((t - 1) * ((m + 1) * Real.pi + 1)) := fun t ht ht' => by
    rcases ht.eq_or_lt with h | h
    · rw [c0 t h.symm.le, ← h, sub_self, zero_mul, g2, k0]
    · unfold lpC; rw [if_neg (not_le.2 h), if_pos ht']
  have c2 : ∀ t : ℝ, 2 ≤ t → lpC cs m j κ γ t = FUSSRAY.wL cs (cs.simple j) (κ (t - 2)) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [c1 t (by linarith) h.symm.le, ← h, sub_self, k0, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, g3]
    · unfold lpC; rw [if_neg (by linarith), if_neg (not_le.2 h)]
  have hcc : Continuous (lpC cs m j κ γ) := by
    refine Continuous.if_le (q1.comp (by fun_prop)) (Continuous.if_le (g1.comp (by fun_prop)) (hcW.comp (q1.comp (by fun_prop))) continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · have ht : t = 2 := ht
      have := (c1 t (by linarith) ht.le).symm.trans (c2 t ht.ge); exact this
    · have ht : t = 1 := ht
      rw [if_pos (by linarith)]
      exact (c0 t ht.le).symm.trans (c1 t ht.ge (by linarith))
  have hreg : ∀ t ∈ Icc (0 : ℝ) 3, ¬ OnMir cs (lpC cs m j κ γ t) := fun t ht => by
    rcases le_total t 1 with h | h
    · rw [c0 t h]; exact (q2 _ ⟨by linarith, by linarith [ht.1]⟩).2
    · rcases le_total t 2 with h' | h'
      · rw [c1 t h h']
        exact (g4 _ (interval_mul hP.le (show t - 1 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩))).1
      · rw [c2 t h']; exact hmw _ (q2 _ ⟨by linarith, by linarith [ht.2]⟩).2
  subst hc
  have e0 : lpC cs m j κ γ (0 * 3) = chP M x' := by rw [zero_mul, c0 0 zero_le_one, sub_zero, k1]
  have e1 : lpC cs m j κ γ (1 * 3) = FUSSRAY.wL cs (cs.simple j) (chP M x') := by rw [one_mul, c2 3 (by norm_num), show (3 : ℝ) - 2 = 1 by norm_num, k1]
  have hrc : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (lpC cs m j κ γ (t * 3)) := fun t ht => hreg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcc3 : Continuous fun t : ℝ => lpC cs m j κ γ (t * 3) := hcc.comp (by fun_prop)
  choose GO o1 o2 using fun l => (q7 l).1
  have o3 : ∀ l, ∀ᶠ z in 𝓝 (chP M x'), GO l 1 z = uS χ m l * p l (uM Φ' z) := fun l =>
    chamber_germ hM χ hm2 hst hH hp hxp (by have := (o1 l 1 (Set.right_mem_Icc.2 zero_le_one)).1; rw [← k1]; exact this) l ((q7 l).2 _ (o1 l) (o2 l)).2
  have start : ∀ l, GO l 0 =ᶠ[𝓝 (ZQ χ m false x' 0)]
      fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m l) := fun l => by
    have := o2 l
    rwa [zero_mul] at this
  refine ⟨hcc3, hrc, e0, e1.trans (congrArg _ e0.symm), fun k => ⟨?_, fun G hG hG0 => ?_⟩⟩
  · have hfl : Fl χ st m (lpC cs m j κ γ (0 * 3)) (GO k 1) := by
      rw [e0, ← k1]; exact (o1 k 1 (Set.right_mem_Icc.2 zero_le_one)).1
    obtain ⟨G, G1, G2⟩ := fct_ex hM χ hm2 hst (γ := fun t => lpC cs m j κ γ (t * 3)) hcc3.continuousOn hrc hfl
    exact ⟨G, G1, by rw [G2]; show ∀ᶠ z in 𝓝 (lpC cs m j κ γ (0 * 3)), _; rw [e0]; exact o3 k⟩
  · have hG0 : ∀ᶠ z in 𝓝 (lpC cs m j κ γ (0 * 3)), G 0 z = uS χ m k * p k (uM Φ' z) := hG0
    rw [e0] at hG0
    show ∀ᶠ z in 𝓝 (lpC cs m j κ γ (0 * 3)), _
    rw [e0]
    -- Read the three restrictions in the parameters of their own paths.
    have back : FCt χ st m (fun t => κ (1 - t)) (fun t => G (t / 3)) := by
      refine along hG (fun t => t / 3) (by fun_prop)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
      intro t ht
      change lpC cs m j κ γ (t / 3 * 3) = _
      rw [show t / 3 * 3 = t by ring, c0 t ht.2]
    have rev : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have back' : FCt χ st m (fun t => κ (1 - t)) (fun t => GO k (1 - t)) :=
      along (o1 k) (fun t => 1 - t) (by fun_prop) rev (fun _ _ => rfl)
    have enter : G (1 / 3) =ᶠ[𝓝 (ZQ χ m false x' 0)] GO k 0 := by
      have e := fct_uniq hM χ hm2 hst
        (q1.comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).continuousOn
        (fun t ht => (q2 _ (rev t ht)).2) back back' (by
          change G (0 / 3) =ᶠ[𝓝 (κ (1 - 0))] GO k (1 - 0)
          rw [zero_div, sub_zero, k1]
          filter_upwards [hG0, o3 k] with z a b; rw [a, b]) 1 (Set.right_mem_Icc.2 zero_le_one)
      change G (1 / 3) =ᶠ[𝓝 (κ (1 - 1))] GO k (1 - 1) at e
      rwa [sub_self, k0] at e
    have turn : FCt χ st m (fun t => γ (t * ((m + 1) * Real.pi + 1)))
        (fun t => G ((1 + t) / 3)) := by
      refine along hG (fun t => (1 + t) / 3) (by fun_prop)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
      intro t ht
      change lpC cs m j κ γ ((1 + t) / 3 * 3) = _
      rw [show (1 + t) / 3 * 3 = 1 + t by ring,
        c1 _ (by linarith [ht.1]) (by linarith [ht.2]), add_sub_cancel_left]
    have leave := (g7 _ turn (Pi.single k 1) (by
      show G ((1 + 0) / 3) =ᶠ[_] _
      rw [add_zero]
      filter_upwards [enter, start k] with z a b
      rw [a, b, basis_eval k (fun l => QU χ st m (OF cs χ st m) z (vO cs χ st m l))])).2
    have out : FCt χ st m κ (fun t z => G ((2 + t) / 3) (FUSSRAY.wL cs (cs.simple j) z)) := by
      refine pull_along hM χ hm2 hst (cs.simple j) (G := fun t => G ((2 + t) / 3)) ?_
      refine along hG (fun t => (2 + t) / 3) (by fun_prop)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
      intro t ht
      change lpC cs m j κ γ ((2 + t) / 3 * 3) = _
      rw [show (2 + t) / 3 * 3 = 2 + t by ring, c2 _ (by linarith [ht.1]), add_sub_cancel_left]
    let T := TO χ m j (Pi.single k 1) (m + 1)
    have out' : FCt χ st m κ (fun t z => ∑ l, (T l : ℂ) * GO l t z) := combination o1 T
    have result := fct_uniq hM χ hm2 hst q1.continuousOn (fun t ht => (q2 t ht).2)
      out out' (by
        show (fun z => G ((2 + 0) / 3) (FUSSRAY.wL cs (cs.simple j) z)) =ᶠ[𝓝 (κ 0)] _
        rw [k0, add_zero]
        change ∀ᶠ z in 𝓝 (ZQ χ m false x' 0),
          G ((1 + 1) / 3) (FUSSRAY.wL cs (cs.simple j) z) =
            ∑ l, (T l : ℂ) * QU χ st m (OF cs χ st m) z (vO cs χ st m l) at leave
        rw [show (1 + 1 : ℝ) = 2 by norm_num] at leave
        filter_upwards [leave, eventually_all.2 start] with z a b
        rw [a]; exact Finset.sum_congr rfl fun l _ => by rw [b l])
      1 (Set.right_mem_Icc.2 zero_le_one)
    change ∀ᶠ z in 𝓝 (κ 1), G ((2 + 1) / 3) (FUSSRAY.wL cs (cs.simple j) z) =
      ∑ l, (T l : ℂ) * GO l 1 z at result
    rw [k1, show (2 + 1 : ℝ) / 3 = 1 by norm_num] at result
    filter_upwards [result, eventually_all.2 o3] with z a b
    rw [a, ← monodromy_row]
    exact Finset.sum_congr rfl fun l _ => by rw [b l]

open CLSOL (RR mem_RR)

-- Use one uniform neighbourhood of δ = 0 for the other mirrors.
-- For the normal root the exponential, hence its projection, never vanishes.
include hM hm2 hst hH in
private theorem regular_turns (σ : Bool) {j : B} {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) m, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ b ∈ roots cs, pr M b (hf M j (uM Φ' (ZQ χ m σ (Function.update x j δ) s)) t) ≠ 0 := by
  have hsj : simpleRoot j ∈ roots cs := F16.Glue.simpleRoot_mem_roots cs j
  have hsup : ∀ i ∈ Finset.univ.erase j, (simpleRoot j : B →₀ ℝ) i = 0 := fun i hi => by simp [simpleRoot, Finsupp.single_apply, (Finset.mem_erase.1 hi).1.symm]
  have key : ∀ b ∈ roots cs, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ Icc (0 : ℝ) m ×ˢ Icc (0 : ℝ) 1, pr M b (hf M j (uM Φ' (ZQ χ m σ (Function.update x j δ) q.1)) q.2) ≠ 0 := fun b hb => by
    by_cases hbj : ∀ i ∈ Finset.univ.erase j, b i = 0
    · obtain ⟨c1, c2⟩ := root_j hb hbj
      filter_upwards [self_mem_nhdsWithin] with δ hδ q hq
      have hδ : 0 < δ := hδ
      have hxp := replace_pos hx hδ
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have h1 := ((qc_path_new hM χ hm2 hst σ hxp).2.1 (q.1 / m) ⟨div_nonneg hq.1.1 hm0.le, (div_le_one hm0).2 hq.1.2⟩).2
      rw [div_mul_cancel₀ _ hm0.ne'] at h1
      have h2 := (off_reg hM χ hm2 hst hH (uM Φ' (ZQ χ m σ (Function.update x j δ) q.1))).1 (by rw [Homeomorph.symm_apply_apply]; exact h1) ⟨simpleRoot j, (mem_RR cs).2 hsj⟩
      rw [c2, hf_normal hM cs]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 c1) (mul_ne_zero (Complex.exp_ne_zero _) h2)
    · have hΦ : Continuous fun q : ℝ × ℝ => uM Φ' (ZQ χ m σ (Function.update x j q.1) q.2) := (uM Φ').continuous.comp (ZQ_joint χ σ x j)
      refine (reg_unif b _ hΦ fun s hs t _ => ?_).filter_mono nhdsWithin_le_nhds
      have h2 : pr M (simpleRoot j) (uM Φ' (ZQ χ m σ (Function.update x j 0) s)) = 0 := (kap_mir hM χ hm2 hH σ hx hs ((mem_RR cs).2 hsj)).2 hsup
      have h3 : hf M j (uM Φ' (ZQ χ m σ (Function.update x j 0) s)) t = uM Φ' (ZQ χ m σ (Function.update x j 0) s) := by unfold hf; rw [h2]; simp
      show pr M b (hf M j (uM Φ' (ZQ χ m σ (Function.update x j 0) s)) t) ≠ 0
      rw [h3]
      exact fun h => hbj ((kap_mir hM χ hm2 hH σ hx hs ((mem_RR cs).2 hb)).1 h)
  have := (CLBOUND.roots_fin cs).eventually_all.2 key
  filter_upwards [this] with δ h s hs t ht b hb using h b hb (s, t) ⟨hs, ht⟩

-- Apply the local normal form at the shrinking end. The unit has a small
-- logarithm throughout the loop. The exact (m+1)-st root argument in
-- turn_htpy determines the lift of the normal argument with fixed ends.
include hM hm2 hst hH in
private theorem carry_turn (σ : Bool) (j : B) {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ γ : ℝ → V × V, γ 0 = ZQ χ m σ (Function.update x j δ) 0 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) (γ 0) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧
      (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
      ∃ (a b a' b' : Rg cs) (κ : Path a b) (g : Path a a') (κ' : Path a' b') (h : Path b b'),
        (∀ t : I, (κ t).1 = uM Φ' (ZQ χ m σ (Function.update x j δ) (t * m))) ∧ (∀ t : I, (g t).1 = uM Φ' (γ (t * ((m + 1) * Real.pi + 1)))) ∧ (∀ t : I, (κ' t).1 = wC cs (cs.simple j) (κ t).1) ∧
        (∀ t : I, (h t).1 = hf M j b.1 t) ∧ ((κ.symm.trans g).trans κ').Homotopic h := by
  classical
  have hpi := Real.pi_pos
  have hP : 0 < (m + 1) * Real.pi + 1 := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have a0 := start_chart hM χ hm2 hst σ (replace_nn hx)
  set z0 := ZQ χ m σ (Function.update x j 0) 0 with hz0
  have hz := fun b hb => kap_mir hM χ hm2 hH σ hx (s := 0) ⟨le_rfl, hm0.le⟩ (b := b) hb
  have h1 : ∀ l, l ≠ j → 0 < psiV χ st m z0 (vO cs χ st m l) := fun l hl => by
    have := congrArg Complex.re (a0.2 l); rw [QU_re'] at this; rw [this]; show 0 < ((Function.update x j 0 l : ℝ) : ℂ).re; rw [Complex.ofReal_re, Function.update_of_ne hl]; exact hx l hl
  obtain ⟨u, R, hR, u1, u2, hu⟩ := loc_O hM χ hm2 hst hH h1 hz
  obtain ⟨N, hN, ht⟩ := turn_htpy hM cs (m := m) hz u1 u2
  have hUn : ∀ᶠ y in 𝓝 (uM Φ' z0), y ∈ N ∧ y ∈ Metric.ball (uM Φ' z0) R ∧ AnalyticAt ℂ u y := (eventually_mem_set.2 hN).and ((Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hR)).and u1.eventually_analyticAt)
  have hU := (uM Φ').continuous.continuousAt.eventually hUn
  filter_upwards [loopO_new hM χ hm2 hst j hx a0 hU,
    regular_turns hM χ hm2 hst hH σ hx, self_mem_nhdsWithin] with δ hl hreg hδ
  have hδ : 0 < δ := hδ
  set x' := Function.update x j δ with hx'
  have hxp : ∀ l, 0 < x' l := replace_pos hx hδ
  obtain ⟨γ, g1, g2, g3, g4, g5, g6, g7⟩ := hl _
    (start_chart hM χ hm2 hst σ (fun l => (hxp l).le))
  obtain ⟨q1, -, -, q4, -⟩ := qc_path_new hM χ hm2 hst σ hxp
  rw [zero_mul] at q4
  have hoff : ∀ z : V × V, ¬ OnMir cs z → ∀ b ∈ roots cs, pr M b (uM Φ' z) ≠ 0 := fun z hz b hb =>
    (off_reg hM χ hm2 hst hH (uM Φ' z)).1 (by rw [Homeomorph.symm_apply_apply]; exact hz) ⟨b, (mem_RR cs).2 hb⟩
  have hin := fun t (ht : t ∈ Icc (0 : ℝ) 1) => interval_mul hP.le ht
  have hγc : Continuous fun t : ℝ => γ (t * ((m + 1) * Real.pi + 1)) := g1.comp (by fun_prop)
  have hγr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ (t * ((m + 1) * Real.pi + 1))) := fun t ht => (g4 _ (hin t ht)).1
  -- Continue the same germ over the turn and over its closing segment.
  have hfl := inn_fl hM χ hm2 hst q4 (mem_OF χ j)
  have e00 : γ (0 * ((m + 1) * Real.pi + 1)) = ZQ χ m σ x' 0 := by rw [zero_mul, g2]
  obtain ⟨G, G1, G2⟩ := fct_ex hM χ hm2 hst (γ := fun t => γ (t * ((m + 1) * Real.pi + 1))) hγc.continuousOn hγr (by rw [e00]; exact hfl)
  obtain ⟨a, ha⟩ := hu _ q4 (by have := (g4 0 ⟨le_rfl, hP.le⟩).2.2.1; rwa [g2] at this)
  have hsame := same_on hM χ hm2 hst hH hγc.continuousOn hγr G1 (H := fun w => a * (pr M (simpleRoot j) w * u w) ^ (m + 1)) (fun t ht => by
      have := (g4 _ (hin t ht)).2.2.2
      exact analyticAt_const.mul ((((pr M (simpleRoot j)).analyticAt _).mul this).pow _)) (by
    show ∀ᶠ z in 𝓝 (γ (0 * ((m + 1) * Real.pi + 1))), _
    rw [e00, G2]; exact ha)
  have hval := (g7 G G1 (Pi.single j 1) (by
    rw [G2]
    exact Eventually.of_forall fun z =>
      (basis_eval j fun l => QU χ st m (OF cs χ st m) z (vO cs χ st m l)).symm)).1.2
        fun l hl => Pi.single_eq_of_ne hl _
  obtain ⟨H, H1, H2, H3, H4⟩ := ht (fun t => uM Φ' (γ (t * ((m + 1) * Real.pi + 1)))) ((uM Φ').continuous.comp hγc).continuousOn (fun t ht => (g4 _ (hin t ht)).2.1) (fun t ht => hoff _ (hγr t ht) _ (F16.Glue.simpleRoot_mem_roots cs j)) (by
      rw [one_mul, g3, e00, uM_W χ hH, gC_wC]) a δ (fun t => ff m (t * ((m + 1) * Real.pi + 1))) (by unfold ff; fun_prop) (by
      unfold ff; rw [zero_mul]; exact min_eq_left (by positivity)) (by unfold ff; rw [one_mul]; exact min_eq_right (by linarith)) (Complex.ofReal_ne_zero.2 hδ.ne') (fun t ht => by
      have v1 := (hsame t ht).self_of_nhds
      have v2 := hval t ht
      rw [← v1, v2, Pi.single_eq_same]; simp)
  rw [e00] at H2 H3
  -- The family of small half turns is a single regular square. This
  -- identifies the local generators on every overlap along the path.
  have hκc : Continuous fun t : ℝ => uM Φ' (ZQ χ m σ x' (t * m)) := (uM Φ').continuous.comp q1
  let F : C(I × I, Rg cs) :=
    ⟨fun q => ⟨hf M j (uM Φ' (ZQ χ m σ x' (q.1 * m))) q.2,
      hreg _ (interval_mul hm0.le q.1.2) _ q.2.2⟩,
    Continuous.subtype_mk ((hf_cont (M := M) (j := j)).comp ((hκc.comp (continuous_subtype_val.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))) _⟩
  have F0 : ∀ s : I, (F (s, 0)).1 = uM Φ' (ZQ χ m σ x' (s * m)) := fun s => hf_zero j _
  have F1 : ∀ s : I, (F (s, 1)).1 = wC cs (cs.simple j) (uM Φ' (ZQ χ m σ x' (s * m))) := fun s => hf_one j _
  let κ : Path (F (0, 0)) (F (1, 0)) := ⟨⟨fun s => F (s, 0), by fun_prop⟩, rfl, rfl⟩
  let κ' : Path (F (0, 1)) (F (1, 1)) := ⟨⟨fun s => F (s, 1), by fun_prop⟩, rfl, rfl⟩
  let h0 : Path (F (0, 0)) (F (0, 1)) := ⟨⟨fun s => F (0, s), by fun_prop⟩, rfl, rfl⟩
  let h : Path (F (1, 0)) (F (1, 1)) := ⟨⟨fun s => F (1, s), by fun_prop⟩, rfl, rfl⟩
  have z00 : ZQ χ m σ x' (((0 : I) : ℝ) * m) = ZQ χ m σ x' 0 := by rw [show ((0 : I) : ℝ) = 0 from rfl, zero_mul]
  let g : Path (F (0, 0)) (F (0, 1)) := ⟨⟨fun t => ⟨uM Φ' (γ (t * ((m + 1) * Real.pi + 1))), hoff _ (hγr t t.2)⟩, Continuous.subtype_mk (((uM Φ').continuous.comp hγc).comp continuous_subtype_val) _⟩, by
      refine Subtype.ext ?_; rw [F0, z00]; show uM Φ' (γ (((0 : I) : ℝ) * _)) = _; rw [show ((0 : I) : ℝ) = 0 from rfl, e00], by
      refine Subtype.ext ?_; rw [F1, z00]; show uM Φ' (γ (((1 : I) : ℝ) * _)) = _; rw [show ((1 : I) : ℝ) = 1 from rfl, one_mul, g3, uM_W χ hH, gC_wC]⟩
  have hgh : g.Homotopic h0 := by
    refine ⟨{ toFun := fun q => ⟨H (q.1, q.2), H4 _ ⟨q.1.2, q.2.2⟩⟩, continuous_toFun := ?_, map_zero_left := fun t => ?_, map_one_left := fun t => ?_, prop' := fun t s hs => ?_ }⟩
    · refine Continuous.subtype_mk ?_ _
      exact H1.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
    · exact Subtype.ext (H2 t t.2).1
    · refine Subtype.ext ((H2 t t.2).2.trans ?_)
      show _ = hf M j (uM Φ' (ZQ χ m σ x' (((0 : I) : ℝ) * m))) t
      rw [z00]
    · rcases hs with rfl | hs
      · refine Subtype.ext ((H3 t t.2).1.trans ?_)
        show _ = uM Φ' (γ (((0 : I) : ℝ) * _)); rw [show ((0 : I) : ℝ) = 0 from rfl, e00]
      · rw [Set.mem_singleton_iff] at hs; subst hs
        refine Subtype.ext ((H3 t t.2).2.trans ?_)
        show _ = uM Φ' (γ (((1 : I) : ℝ) * _)); rw [show ((1 : I) : ℝ) = 1 from rfl, one_mul, g3, uM_W χ hH, gC_wC]
  refine ⟨γ, g2, by rw [g3, g2], g5, g6, _, _, _, _, κ, g, κ', h, fun t => F0 t, fun t => rfl, fun t => ?_, fun t => ?_, path_alg κ g h0 κ' h hgh (sq_path F h0 κ' κ h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)⟩
  · show (F (t, 1)).1 = wC cs (cs.simple j) (F (t, 0)).1; rw [F1, F0]
  · show hf M j _ t = hf M j (F (1, 0)).1 t; rw [F0]

-- Rigidity of the scale only needs equality across edges oriented by χ.
include hM in
private theorem common_factor {a : B → ℝ}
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

include hM hst hm2 hH in
private theorem normalize_wall : ∃ p, PNorm cs χ m (uM Φ') p := by
  classical
  obtain ⟨weights, hw⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, p1, p2, p3, -, -, p6, p7, -, p9⟩ := Z3Wall.lem_wall (m := m) hM χ (by omega) hw
  choose a a1 a2 using fun l =>
    coord_wall hM χ hm2 hst hH l (p := p l) (p2 l) fun f hf hz => (p7 l f hf).1 hz
  obtain ⟨i0⟩ : Nonempty B := hM.1
  have same : ∀ i, a i = a i0 := by
    intro i
    refine common_factor hM χ (a := a) ?_ i i0
    intro k l hk hl hG
    obtain ⟨N, e, n1, n2, n3, n4, n5⟩ := p6 k
    exact nb_eq hM χ hm2 hst hH (fun l => (p1 l).1) p2 a1 a2 hk hl hG (p9 k l) n1 n2 n3 n4 n5
  let r := a i0
  have hr : 0 < r := a1 i0
  refine ⟨fun l z => (r : ℂ) * p l z, ?_⟩
  constructor
  · intro l
    have h := (p1 l).lin (cs := cs) (χ := χ) (m := m) (p1 l) (r : ℂ) 0
    simpa using h
  · intro l y hy
    obtain ⟨h1, h2⟩ := p2 l y hy
    rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, h1, mul_zero]
    exact ⟨rfl, mul_pos hr h2⟩
  · intro l z hz h
    rw [p3 l z hz h, mul_zero]
  · intro j
    obtain ⟨N, e, n1, n2, n3, n4, n5⟩ := p6 j
    exact ⟨N, fun z => r * e z, n1, n2, fun z hz => analyticAt_const.mul (n3 z hz),
      fun z hz => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (n4 z hz),
      fun z hz => by rw [n5 z hz]; ring⟩
  · intro j k
    have e1 : (fun z => uS χ m k * ((r : ℂ) * p k z)) =
        fun z => (r : ℂ) * (uS χ m k * p k z) := funext fun z => by ring
    have e2 : Tq χ m (fun k z => uS χ m k * ((r : ℂ) * p k z)) j k = fun z => (r : ℂ) * Tq χ m (fun k z => uS χ m k * p k z) j k z := funext fun z => by
      unfold Tq; split_ifs <;> ring
    rw [e2, e1]
    obtain ⟨F, hsol, hstart, hend⟩ := p9 j k
    refine ⟨fun z => (r : ℂ) * F z, fun z hz => ?_,
      fun z hz hz' => congrArg ((r : ℂ) * ·) (hstart z hz hz'),
      fun z hz hz' => congrArg ((r : ℂ) * ·) (hend z hz hz')⟩
    simpa using (SOLM.isSol_lin cs χ m (hsol z hz) (hsol z hz) (r : ℂ) 0).1
  · intro z hz l
    rw [a2 l z hz, same l]

-- Iterating the given symmetry by ζ determines the second endpoint.
private theorem rotated_chamber {Ψ : (V × V) ≃ₜ (V × V)}
    (hz : ∀ z, Ψ (ze χ m z) = ze χ m (Ψ z)) (σ : Bool) (y : B → ℝ) :
    vc cs (toVC cs (Ψ (ZQ χ m σ y m))) =
      zq χ m σ • vc cs (toVC cs (Ψ (chP M y))) := by
  rw [path_target]
  cases σ with
  | false => simp [chE, zq]
  | true =>
    unfold chE zq
    rw [ite_eq_left rfl, ite_eq_left rfl]
    let θ := Real.pi / ((m : ℝ) * χ.order + 2)
    have zero : ∀ z, ROTCM.rotL B 0 z = z := fun z => by rw [ROTCM.rotL_apply]; simp
    have step : ∀ z, Ψ (ROTCM.rotL B θ z) = ROTCM.rotL B θ (Ψ z) := hz
    have iterate : ∀ n : ℕ, ∀ z, Ψ (ROTCM.rotL B (n * θ) z) = ROTCM.rotL B (n * θ) (Ψ z) := by
      intro n
      induction n with
      | zero => intro z; rw [Nat.cast_zero, zero_mul, zero, zero]
      | succ n ih =>
        intro z
        rw [show ((n + 1 : ℕ) : ℝ) * θ = θ + n * θ by push_cast; ring,
            ROTCM.rotL_add, ROTCM.rotL_add, step, ih]
    have angle : (m : ℝ) * θ = Real.pi * m / ((m : ℝ) * χ.order + 2) := by unfold θ; ring
    have cancel : ROTCM.rotL B (m * θ) (chZ χ m y) = chP M y := by
      unfold chZ; rw [angle, ← ROTCM.rotL_add, add_neg_cancel, zero]
    have e : Ψ (chZ χ m y) = ROTCM.rotL B (-(m * θ)) (Ψ (chP M y)) := by
      rw [← cancel, iterate, ← ROTCM.rotL_add, neg_add_cancel, zero]
    rw [e, rot_vc, angle]
end Charts

section Final
local notation "I" => unitInterval
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem full_loops_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro) :
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), FullSt cs χ m st ro Ψ ∧
      (∃ p : B → (B → ℂ) → ℂ, PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p ∧ ∀ z, Cham M z → ∀ l, QC χ m false z l = uS χ m l * p l (vc cs (toVC cs (Ψ z)))) ∧
      ∀ (σ : Bool) (j : B) (x : B → ℝ), (∀ l, l ≠ j → 0 < x l) → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∃ γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ), γ 0 = ZQ χ m σ (Function.update x j δ) 0 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) (γ 0) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧
          (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
          ∃ (a b a' b' : Rg cs) (κ : Path a b) (g : Path a a') (κ' : Path a' b') (h : Path b b'),
            (∀ t : I, (κ t).1 = vc cs (toVC cs (Ψ (ZQ χ m σ (Function.update x j δ) (t * m))))) ∧ (∀ t : I, (g t).1 = vc cs (toVC cs (Ψ (γ (t * ((m + 1) * Real.pi + 1)))))) ∧ (∀ t : I, (κ' t).1 = wC cs (cs.simple j) (κ t).1) ∧
            (∀ t : I, (h t).1 = zq χ m σ • hf M j (vc cs (toVC cs (Ψ (chP M (Function.update x j δ))))) t) ∧ ((κ.symm.trans g).trans κ').Homotopic h := by
  obtain ⟨Φ', hH⟩ := PeriodMap.period_new cs hM χ m hm2 st hst ro hR
  obtain ⟨Ψ, hu, hF⟩ := fullW cs hM χ m hm2 st hst ro hR hH
  refine ⟨Ψ, hF, ?_, ?_⟩
  swap
  · intro σ j x hx
    have hend := rotated_chamber χ (cs := cs) hF.2.2.2.2.1 σ
    have hlin : ∀ (c : ℂ) (y : B → ℂ) (t : ℝ), hf M j (c • y) t = c • hf M j y t := fun c y t => by
      unfold hf; rw [map_smul, smul_add, smul_smul, smul_eq_mul]; congr 2; ring
    filter_upwards [carry_turn hM χ hm2 hst hH σ j hx] with δ h
    obtain ⟨γ, g1, g2, g3, g4, a, b, a', b', κ, g, κ', h, k1, k2, k3, k4, k5⟩ := h
    refine ⟨γ, g1, g2, g3, g4, a, b, a', b', κ, g, κ', h, fun t => (k1 t).trans (hu _).symm, fun t => (k2 t).trans (hu _).symm, k3, fun t => ?_, k5⟩
    have hb : b.1 = zq χ m σ • vc cs (toVC cs (Ψ (chP M (Function.update x j δ)))) := by
      rw [← hend, hu]
      have := k1 1
      rw [κ.target] at this
      rw [this, show ((1 : I) : ℝ) = 1 from rfl, one_mul]
    rw [k4, hb, hlin]
  · obtain ⟨p, hp⟩ := normalize_wall hM χ hm2 hst hH
    have ep : PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p := by
      rw [show (fun z => vc cs (toVC cs (Ψ z))) = uM Φ' from funext hu]
      exact hp
    exact ⟨p, ep, chamber_value χ ep⟩

theorem full_c_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro) :
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), FullSt cs χ m st ro Ψ ∧
      ∃ p : B → (B → ℂ) → ℂ, PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p ∧
        ∀ z, Cham M z → ∀ l, QC χ m false z l = uS χ m l * p l (vc cs (toVC cs (Ψ z))) := by
  obtain ⟨Ψ, hΨ, hp, -⟩ := full_loops_new cs hM χ m hm2 st hst ro hR
  exact ⟨Ψ, hΨ, hp⟩

end Final

#print axioms hf_dj_new
#print axioms qc_path_new
#print axioms loopO_new
#print axioms loop_mono_new
#print axioms full_loops_new
#print axioms full_c_new
end MilnorFibres.BaseLoops
