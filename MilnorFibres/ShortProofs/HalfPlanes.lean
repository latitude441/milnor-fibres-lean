/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.HalfPlanesLines
import Library.MilnorSteps.UpComplNull

/-!
# Lemma 8.8

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

At each pole (including infinity), zero residue gives a meromorphic branch $w=F=z^{-d}$ in a local coordinate (take a $d$th root of $1/F$, where $d$ is the pole order of $F$). Choose disjoint discs $|z|<\rho$ and $H$ exceeding $\max u$ on their compact complement. Thus $\{u=H\}$ consists of finitely many lines, each mapped bijectively onto $\Im w=H$ or $\Im w=-H$. Each line accumulates at its pole.

Charts with $\Im F>0$ differ by real translations, so vertical translation defines a flow between arbitrary positive heights. Indeed finite $|dF|$-length precludes approaching poles since $|w|\to\infty$, and any accumulation point at positive height permits continuation. Hence the flow identifies $\{u>0\}$ with $\{u=H\}\times(0,\infty)$. Continuing $\pm w$ vertically from each line therefore gives the required biholomorphism.

Inside each disc upward flow increases $|\Im w|$ at fixed $\Re w$, staying inside with unchanged sign. Thus each component meets exactly one disc with constant sign there. Take $\eps$ sufficiently small.

The same proof step by step, with the names of the Lean lemmas:

(a) At a pole (also at infinity) the zero residue gives a single-valued primitive `H = ± F`. `1/H` has a removable zero of some order `d`, and a `d`-th root `z` of `1/H` is a local coordinate, `H = z^{-d}` (`coord`). So the points near the pole with `Im H ≠ 0` lie on the finitely many branches `z = ω^k (± v)^{-1/d}`, `Im v > 0`, `|v| > R` (`pole_lines`). On a branch `H = ± v`, `u = Im v` (`branch`).
(b) `u` is bounded on the compact complement of the discs, so the branches cover `{u > R}` (`ends_lines`): `{u = h}`, `h > R`, is a finite union of lines, each mapped bijectively onto `Im w = h` or `Im w = -h`.
(c) A segment `F = v + t w`, `0 ≤ t ≤ 1`, of positive height lifts to `{u > 0}`: the lifts up to a time `T` have bounded length, `1/(p - q)` stays bounded on them at each pole `q`, so their ends accumulate at a point of positive height, where the coordinate `F` continues them (`chart`, `Part.off_pole`, `Part.extend`, `lift_ex`); two lifts agree (`lift_uniq`). So vertical translation of `F` is a flow `φ_a` on `{u > 0}` between arbitrary positive heights (`fl`, `fl_up`, `fl_add`). Charts with `Im F > 0` differ by real translations, so `φ_a` is holomorphic, first for short times (`fl_small`), then always (`fl_hol`).
(d) `Φ_j(v) = φ_{-T}(λ_j(v + iT))`, `T = R + 1`, continues the line `λ_j` downwards (`Ph`). The `Φ_j` are holomorphic with `u(Φ_j(v)) = Im v`, injective with disjoint images that cover `{u > 0}`, since `φ_T` moves each point to `{u > R}` (`Lines.ph`, `ph_inj`, `ph_cov`). The images are open and connected; so they are the components, and there are finitely many (`Lines.comp`). This gives (1).
(e) In a disc the upward flow keeps `Re w` and the sign and increases `|Im w|`, so it stays in the disc: `Φ_j = λ_j` on `{Im v > 0, |v| > R}` (`Lines.ph_eq`). So a component meets the disc of its own pole only, with one sign. `dH/dp = ± g_*` near the pole `*`, because `(dH/dp)² = φ` and the quotient by the leading term has a limit `± 1` (`lim_sign`). This gives (2).

FIDELITY STATEMENT

The statement of the paper:

\begin{enumerate}
\item $F$ induces a biholomorphic map from each $\Omega_j$ onto the upper half plane.
\item There are finitely many $\Omega_j$. There is $\eps>0$ such that for each $j$ exactly one of the sets $\Omega_j\cap\{|p|>1/\eps\}$ and $\Omega_j\cap\{0<|p|<\eps\}$, the second one only if $0\in\mathcal P$, is not empty, and there is a sign $\eps_j$ with $g_j=\eps_jg_\infty$ on the first set or $g_j=\eps_jg_0$ on the second one.
\end{enumerate}

The Lean statement:

The statement is for each `n ≥ 2` and `m ≥ 1`, for `x ≠ 0` in `Π_{n,m}` with `r_1(x) = r_2(x) = 0`; the print has odd `m`. Notation: `upot = u = |Im F|`, `Up = {u > 0}` outside the pole, `Comps` = the components `Ω_j`, `gp u` = the branch `g_j`, `gi`, `g0` = `g_∞`, `g_0` given by their squares and leading terms, `aa`, `bb` at `-1` = `r_1`, `r_2`, `zc x = 0` = "0 is a pole", `Xor'` = "exactly one".
USED FROM THE LIBRARY: the potential `u` (`pot_phi`), the primitive `H` at the ends and the growth of `φ` (`area_main`, first part only).
-/
set_option linter.all false
namespace MilnorFibres.HalfPlanes
open Complex Set MeasureTheory Filter Topology Metric PLZ1

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

theorem out_conn {r : ℝ} (hr : 0 < r) : IsPreconnected {p : ℂ | r < ‖p‖} := by
  have : {p : ℂ | r < ‖p‖} = exp '' (Complex.reLm ⁻¹' (Ioi (Real.log r))) := by
    ext p; constructor
    · intro hp
      have hp : r < ‖p‖ := hp
      have h0 : p ≠ 0 := norm_pos_iff.1 (hr.trans hp)
      exact ⟨log p, by show Real.log r < (log p).re; rw [Complex.log_re]; exact Real.log_lt_log hr hp, Complex.exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩
      have hz : Real.log r < z.re := hz
      show r < ‖exp z‖
      rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hr).1 hz
  rw [this]
  exact ((convex_Ioi _).linear_preimage _).isPreconnected.image _ Complex.continuous_exp.continuousOn
theorem pun_conn {r : ℝ} (hr : 0 < r) : IsPreconnected {p : ℂ | p ≠ 0 ∧ ‖p‖ < r} := by
  have : {p : ℂ | p ≠ 0 ∧ ‖p‖ < r} = exp '' (Complex.reLm ⁻¹' (Iio (Real.log r))) := by
    ext p; constructor
    · rintro ⟨h0, hp⟩
      exact ⟨log p, by show (log p).re < Real.log r; rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.2 h0) hp, Complex.exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩
      have hz : z.re < Real.log r := hz
      refine ⟨exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hz
  rw [this]
  exact ((convex_Iio _).linear_preimage _).isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- a continuous square root of a function with limit `1` has a limit `± 1` -/
theorem lim_sign {l : Filter ℂ} (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) {q : ℂ → ℂ} {s₀ : Set ℂ} (hs : s₀ ∈ l) (hq : ContinuousOn q s₀) (h : Tendsto (fun p => q p ^ 2) l (𝓝 1)) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ Tendsto q l (𝓝 κ) := by
  have h1 : ∀ᶠ p in l, ‖q p ^ 2 - 1‖ < 1 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (gt_mem_nhds one_pos); exact this
  obtain ⟨t, ht, hts, htc⟩ := hl _ (inter_mem hs h1)
  have h2 : ∀ p ∈ t, (q p).re ≠ 0 := fun p hp h0 => by
    have h3 : ‖q p ^ 2 - 1‖ < 1 := (hts hp).2
    have h4 := (Complex.abs_re_le_norm (q p ^ 2 - 1)).trans_lt h3
    have h5 : (q p ^ 2 - 1).re = -((q p).im ^ 2) - 1 := by rw [sq, sub_re, mul_re, h0, one_re]; ring
    rw [h5, abs_lt] at h4; nlinarith [sq_nonneg (q p).im]
  have hc : ContinuousOn (fun p => (q p).re) t := Complex.continuous_re.comp_continuousOn (hq.mono fun p hp => (hts hp).1)
  have key : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) → (∀ p ∈ t, 0 < κ * (q p).re) → Tendsto q l (𝓝 κ) := fun κ hκ hp => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_iff_norm_sub_tendsto_zero.1 h)
    filter_upwards [ht] with p hpt
    have hκ2 : (κ:ℂ) * κ = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
    have e1 : q p ^ 2 - 1 = (q p - κ) * (q p + κ) := by linear_combination hκ2
    have e2 : 1 ≤ ‖q p + κ‖ := by
      have h3 := hp p hpt
      have h4 := Complex.abs_re_le_norm (q p + κ)
      rw [add_re, ofReal_re] at h4
      refine le_trans ?_ h4
      rcases hκ with h | h <;> rw [h] at h3 ⊢
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    rw [e1, norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) e2
  by_cases hpos : ∀ p ∈ t, 0 < (q p).re
  · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) fun p hp => by rw [one_mul]; exact hpos p hp⟩
  · push Not at hpos
    obtain ⟨p₀, hp0, hp1⟩ := hpos
    refine ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) fun p hp => ?_⟩
    by_contra h3
    have h4 : 0 ≤ (q p).re := by linarith
    obtain ⟨y, hy, hy0⟩ := htc.intermediate_value hp0 hp hc ⟨hp1, h4⟩
    exact h2 y hy hy0

theorem cob_basis : ∀ s ∈ Bornology.cobounded ℂ, ∃ t ∈ Bornology.cobounded ℂ, t ⊆ s ∧ IsPreconnected t := fun s hs => by
  obtain ⟨r, hr⟩ := cob_iff.1 (show ∀ᶠ p in Bornology.cobounded ℂ, p ∈ s from hs)
  exact ⟨{p | max r 1 < ‖p‖}, cob_iff.2 ⟨max r 1, fun p hp => hp⟩, fun p hp => hr p ((le_max_left _ _).trans_lt hp), out_conn (by positivity)⟩
theorem pun_basis : ∀ s ∈ 𝓝[≠] (0:ℂ), ∃ t ∈ 𝓝[≠] (0:ℂ), t ⊆ s ∧ IsPreconnected t := fun s hs => by
  obtain ⟨r, hr, h⟩ := pun_iff.1 (show ∀ᶠ p in 𝓝[≠] (0:ℂ), p ∈ s from hs)
  exact ⟨{p | p ≠ 0 ∧ ‖p‖ < r}, pun_iff.2 ⟨r, hr, fun p h1 h2 => ⟨h1, h2⟩⟩, fun p hp => h p hp.1 hp.2, pun_conn hr⟩

/-- the facts on one branch `lam₀` with `H (lam₀ v) = s v` -/
theorem branch (hP : Pot φ Pole u) {E : Set ℂ} {H : ℂ → ℂ} {M₀ M₁ : ℝ} (hE : Ends Pole u E H M₀ M₁) {lam₀ : ℂ → ℂ} {s : ℝ} (hs : s = 1 ∨ s = -1) {v : ℂ} (hv : 0 < v.im)
    (hE' : lam₀ v ∈ E) (hd : DifferentiableAt ℂ lam₀ v) (hH : ∀ᶠ v' in 𝓝 v, H (lam₀ v') = s * v') :
    lam₀ v ∈ Up Pole u ∧ u (lam₀ v) = v.im ∧ HasDerivAt lam₀ (gp u (lam₀ v))⁻¹ v ∧ gp u (lam₀ v) = s * deriv H (lam₀ v) := by
  have h1 := hE.abs _ hE'
  have h2 := hH.self_of_nhds
  have h3 : u (lam₀ v) = v.im := by
    rw [h1, h2, im_ofReal_mul]; rcases hs with h | h <;> rw [h] <;> simp [abs_of_pos hv]
  have hU : lam₀ v ∈ Up Pole u := ⟨hE.sub _ hE', by rw [h3]; exact hv⟩
  obtain ⟨e, he, h4, h5⟩ := hE.deriv_eq hP hE' hU.2
  have h6 : e = s := by
    rw [h3, h2, im_ofReal_mul] at h4; exact mul_right_cancel₀ hv.ne' h4
  subst h6
  have hg := gp_ne hP hU
  have hee : (e:ℂ) * e = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have he0 : (e:ℂ) ≠ 0 := fun h => by rw [h, zero_mul] at hee; exact zero_ne_one hee
  refine ⟨hU, h3, ?_, by rw [h5.deriv]; linear_combination (-gp u (lam₀ v)) * hee⟩
  have h7 := h5.comp v hd.hasDerivAt
  have h8 : HasDerivAt (fun v' => H (lam₀ v')) (e:ℂ) v := by
    have : HasDerivAt (fun v' : ℂ => (e:ℂ) * v') e v := by simpa using (hasDerivAt_id v).const_mul (e:ℂ)
    exact this.congr_of_eventuallyEq hH
  have h9 := h7.unique h8
  have h10 : deriv lam₀ v = (gp u (lam₀ v))⁻¹ := by
    have h11 : gp u (lam₀ v) * deriv lam₀ v = 1 := mul_left_cancel₀ he0 (by rw [← mul_assoc, h9, mul_one])
    exact (eq_inv_of_mul_eq_one_right h11)
  rw [← h10]; exact hd.hasDerivAt

/-- Lemma 8.8 -/
theorem ends_lines (hP : Pot φ Pole u) {hole : Prop} (hPole : ∀ p, p ∈ Pole ↔ p = 0 ∧ hole) {ρ₁ ρ₂ M₀ M₁ : ℝ} {H : ℂ → ℂ}
    (h2 : 0 < ρ₂) (h12 : ρ₂ < ρ₁) (hE : Ends Pole u {p | ρ₁ < ‖p‖ ∨ (hole ∧ p ≠ 0 ∧ ‖p‖ < ρ₂)} H M₀ M₁)
    (t1 : Tendsto (fun p => ‖H p‖) (Bornology.cobounded ℂ) atTop) (t2 : hole → Tendsto (fun p => ‖H p‖) (𝓝[≠] (0:ℂ)) atTop) :
    ∃ (J : Type) (_ : Finite J) (inf : J → Prop) (sg : J → ℝ) (R : ℝ) (lam : J → ℂ → ℂ), Lines Pole u R lam ∧ (∀ j, sg j = 1 ∨ sg j = -1) ∧ (∀ j, ¬ inf j → hole) ∧ (∃ j, inf j) ∧ (hole → ∃ j, ¬ inf j) ∧
      (∀ j v, 0 < v.im → R < ‖v‖ → gp u (lam j v) = sg j * deriv H (lam j v) ∧ (inf j → ρ₁ < ‖lam j v‖) ∧ (¬ inf j → lam j v ≠ 0 ∧ ‖lam j v‖ < ρ₂)) ∧
      (∃ ε₀ > 0, ∀ p ∈ Up Pole u, (1 / ε₀ < ‖p‖ → ∃ j v, 0 < v.im ∧ R < ‖v‖ ∧ inf j ∧ lam j v = p) ∧ (hole → ‖p‖ < ε₀ → ∃ j v, 0 < v.im ∧ R < ‖v‖ ∧ ¬ inf j ∧ lam j v = p)) ∧
      (∀ j, ∀ ε > 0, ∃ T : ℝ, ∀ v : ℂ, 0 < v.im → T < ‖v‖ → (inf j → 1 / ε < ‖lam j v‖) ∧ (¬ inf j → ‖lam j v‖ < ε)) := by
  classical
  have h1 : 0 < ρ₁ := h2.trans h12
  have hHd : ∀ p, (ρ₁ < ‖p‖ ∨ (hole ∧ p ≠ 0 ∧ ‖p‖ < ρ₂)) → DifferentiableAt ℂ H p := fun p hp => by obtain ⟨c, hc⟩ := hE.diff p hp; exact hc.differentiableAt
  have hinv : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 1 / ρ₁ → ρ₁ < ‖x⁻¹‖ := fun x hx h => by
    rw [norm_inv]; rw [one_div] at h; exact (lt_inv_comm₀ h1 (norm_pos_iff.2 hx)).2 h
  -- the pole at infinity
  obtain ⟨I₁, fI₁, sg₁, mu₁, R₁, hR₁, ne₁, hs₁, a₁, inj₁, cov₁, far₁⟩ := pole_lines (f := fun x => H x⁻¹) (r := 1 / ρ₁) (by positivity)
    (fun x hx hxr => (hHd _ (Or.inl (hinv x hx hxr))).comp x (differentiableAt_inv hx)) (t1.comp Filter.tendsto_inv₀_nhdsNE_zero)
  -- the pole at zero, if there is one
  obtain ⟨I₂, fI₂, sg₂, mu₂, R₂, hR₂, ne₂, hs₂, hh₂, a₂, inj₂, cov₂, far₂⟩ : ∃ (I₂ : Type) (_ : Fintype I₂) (sg : I₂ → ℝ) (mu : I₂ → ℂ → ℂ) (R : ℝ), 0 < R ∧ (hole → Nonempty I₂) ∧ (∀ i, sg i = 1 ∨ sg i = -1) ∧ (I₂ → hole) ∧
      (∀ i v, 0 < v.im → R < ‖v‖ → mu i v ≠ 0 ∧ ‖mu i v‖ < ρ₂ ∧ H (mu i v) = sg i * v ∧ DifferentiableAt ℂ (mu i) v) ∧
      (∀ i j v v', 0 < v.im → R < ‖v‖ → 0 < v'.im → R < ‖v'‖ → mu i v = mu j v' → i = j ∧ v = v') ∧
      (hole → ∀ R' : ℝ, ∃ r' > 0, ∀ x, x ≠ 0 → ‖x‖ < r' → (H x).im ≠ 0 → ∃ i v, 0 < v.im ∧ R < ‖v‖ ∧ R' < ‖v‖ ∧ mu i v = x) ∧
      (∀ i, ∀ r' > 0, ∃ T : ℝ, ∀ v : ℂ, 0 < v.im → T < ‖v‖ → ‖mu i v‖ < r') := by
    by_cases hh : hole
    · obtain ⟨I, fI, sg, mu, R, a, b, c, d, e, f, g⟩ := pole_lines (f := H) h2 (fun x hx hxr => hHd _ (Or.inr ⟨hh, hx, hxr⟩)) (t2 hh)
      exact ⟨I, fI, sg, mu, R, a, fun _ => b, c, fun _ => hh, d, e, fun _ => f, g⟩
    · exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, 1, one_pos, fun h => absurd h hh, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun h => absurd h hh, fun i => i.elim⟩
  obtain ⟨r₁, hr₁, c₁⟩ := cov₁ 0
  obtain ⟨r₂, hr₂, c₂⟩ : ∃ r > 0, hole → ∀ x, x ≠ 0 → ‖x‖ < r → (H x).im ≠ 0 → ∃ i v, 0 < v.im ∧ R₂ < ‖v‖ ∧ (0:ℝ) < ‖v‖ ∧ mu₂ i v = x := by
    by_cases hh : hole
    · obtain ⟨r, a, b⟩ := cov₂ hh 0; exact ⟨r, a, fun _ => b⟩
    · exact ⟨1, one_pos, fun h => absurd h hh⟩
  -- the bound of `u` on the compact complement of the discs
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p : ℂ, ‖p‖ ≤ max ρ₁ (1 / r₁) → (hole → min r₂ ρ₂ ≤ ‖p‖) → u p ≤ C := by
    have ha : 0 < min r₂ ρ₂ := lt_min hr₂ h2
    have hK : IsCompact {p : ℂ | ‖p‖ ≤ max ρ₁ (1 / r₁) ∧ (hole → min r₂ ρ₂ ≤ ‖p‖)} := by
      refine (isCompact_closedBall (0:ℂ) (max ρ₁ (1 / r₁))).of_isClosed_subset ?_ fun p hp => mem_closedBall_zero_iff.2 hp.1
      by_cases h : hole
      · simp only [h, true_imp_iff]
        exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const continuous_norm)
      · simp only [h, false_imp_iff, and_true]
        exact isClosed_le continuous_norm continuous_const
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := u) fun p hp => (hP.contAt fun h => by
      obtain ⟨h1, h2⟩ := (hPole p).1 h
      have := hp.2 h2; rw [h1, norm_zero] at this; linarith).continuousWithinAt
    exact ⟨C, fun p h1 h2 => (le_abs_self _).trans (hC p ⟨h1, h2⟩)⟩
  let R := max (max R₁ R₂) (max C 0)
  have hRa : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRb : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRc : C ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  let lam : I₁ ⊕ I₂ → ℂ → ℂ := Sum.elim (fun i v => (mu₁ i v)⁻¹) mu₂
  let sg : I₁ ⊕ I₂ → ℝ := Sum.elim sg₁ sg₂
  let inf : I₁ ⊕ I₂ → Prop := fun j => j.isLeft = true
  have hop : ∀ (R' : ℝ) (v : ℂ), 0 < v.im → R' < ‖v‖ → ∀ᶠ v' in 𝓝 v, 0 < v'.im ∧ R' < ‖v'‖ := fun R' v h h' =>
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)).and (continuous_norm.continuousAt.eventually (lt_mem_nhds h'))
  have hsg : ∀ j, sg j = 1 ∨ sg j = -1 := by rintro (i | i); exacts [hs₁ i, hs₂ i]
  have hin : ∀ j v, 0 < v.im → R < ‖v‖ → (inf j → ρ₁ < ‖lam j v‖) ∧ (¬ inf j → lam j v ≠ 0 ∧ ‖lam j v‖ < ρ₂) := by
    rintro (i | i) v hv hR
    · obtain ⟨b1, b2, -, -⟩ := a₁ i v hv (hRa.trans_lt hR)
      exact ⟨fun _ => hinv _ b1 b2, fun h => absurd rfl h⟩
    · obtain ⟨b1, b2, -, -⟩ := a₂ i v hv (hRb.trans_lt hR)
      exact ⟨fun h => absurd h (by simp [inf]), fun _ => ⟨b1, b2⟩⟩
  have hfact : ∀ j v, 0 < v.im → R < ‖v‖ → lam j v ∈ Up Pole u ∧ u (lam j v) = v.im ∧ HasDerivAt (lam j) (gp u (lam j v))⁻¹ v ∧ gp u (lam j v) = sg j * deriv H (lam j v) := by
    intro j v hv hR
    refine branch hP hE (hsg j) hv ?_ ?_ ?_
    · rcases j with i | i
      · exact Or.inl ((hin (Sum.inl i) v hv hR).1 rfl)
      · exact Or.inr ⟨hh₂ i, (hin (Sum.inr i) v hv hR).2 (by simp [inf])⟩
    · rcases j with i | i
      · obtain ⟨b1, -, -, b4⟩ := a₁ i v hv (hRa.trans_lt hR); exact b4.inv b1
      · exact (a₂ i v hv (hRb.trans_lt hR)).2.2.2
    · filter_upwards [hop R v hv hR] with v' hv'
      rcases j with i | i
      · exact (a₁ i v' hv'.1 (hRa.trans_lt hv'.2)).2.2.1
      · exact (a₂ i v' hv'.1 (hRb.trans_lt hv'.2)).2.2.1
  -- the points near a pole
  have near₁ : ∀ p ∈ Up Pole u, ρ₁ < ‖p‖ → p ≠ 0 ∧ (H (p⁻¹)⁻¹).im ≠ 0 := fun p hp h => by
    refine ⟨norm_pos_iff.1 (h1.trans h), fun h3 => ?_⟩
    rw [inv_inv] at h3
    have := hE.abs p (Or.inl h); rw [h3, abs_zero] at this; have := hp.2; linarith
  have near₂ : ∀ p ∈ Up Pole u, hole → ‖p‖ < ρ₂ → p ≠ 0 ∧ (H p).im ≠ 0 := fun p hp hh h => by
    have h0 : p ≠ 0 := fun h0 => hp.1 ((hPole p).2 ⟨h0, hh⟩)
    refine ⟨h0, fun h3 => ?_⟩
    have := hE.abs p (Or.inr ⟨hh, h0, h⟩); rw [h3, abs_zero] at this; have := hp.2; linarith
  have hiv : ∀ (p : ℂ) (r : ℝ), 0 < r → 1 / r < ‖p‖ → ‖p⁻¹‖ < r := fun p r hr h => by
    rw [norm_inv]; rw [one_div] at h; exact (inv_lt_comm₀ (lt_trans (by positivity) h) hr).2 h
  have himle : ∀ v : ℂ, 0 < v.im → v.im ≤ ‖v‖ := fun v hv => (le_abs_self _).trans (Complex.abs_im_le_norm v)
  refine ⟨I₁ ⊕ I₂, inferInstance, inf, sg, R, lam, ⟨lt_max_of_lt_left (lt_max_of_lt_left hR₁), fun j v hv hR => ?_, fun p hp hu => ?_, ?_⟩, hsg, ?_, ?_, ?_, fun j v hv hR => ⟨(hfact j v hv hR).2.2.2, hin j v hv hR⟩, ?_, ?_⟩
  · have := hfact j v hv hR; exact ⟨this.1, this.2.1, this.2.2.1⟩
  · -- the part `u > R` is in the discs
    by_cases b1 : ‖p‖ ≤ max ρ₁ (1 / r₁)
    · have b2 : ¬ (hole → min r₂ ρ₂ ≤ ‖p‖) := fun h => by have := hC p b1 h; linarith
      push Not at b2
      obtain ⟨hh, b3⟩ := b2
      obtain ⟨b4, b5⟩ := near₂ p hp hh (b3.trans_le (min_le_right _ _))
      obtain ⟨i, v, g1, g2, -, g3⟩ := c₂ hh p b4 (b3.trans_le (min_le_left _ _)) b5
      have g4 := (a₂ i v g1 g2).2.2.1
      rw [g3] at g4
      have g5 := hE.abs p (Or.inr ⟨hh, b4, b3.trans_le (min_le_right _ _)⟩)
      have g6 : u p = v.im := by rw [g5, g4, im_ofReal_mul]; rcases hs₂ i with h | h <;> rw [h] <;> simp [abs_of_pos g1]
      exact ⟨Sum.inr i, v, g1, by rw [g6] at hu; exact hu.trans_le (himle v g1), g3⟩
    · push Not at b1
      obtain ⟨b4, b5⟩ := near₁ p hp ((le_max_left _ _).trans_lt b1)
      obtain ⟨i, v, g1, g2, -, g3⟩ := c₁ p⁻¹ (inv_ne_zero b4) (hiv p r₁ hr₁ ((le_max_right _ _).trans_lt b1)) b5
      have g4 : H (mu₁ i v)⁻¹ = _ := (a₁ i v g1 g2).2.2.1
      rw [g3, inv_inv] at g4
      have g5 := hE.abs p (Or.inl ((le_max_left _ _).trans_lt b1))
      have g6 : u p = v.im := by rw [g5, g4, im_ofReal_mul]; rcases hs₁ i with h | h <;> rw [h] <;> simp [abs_of_pos g1]
      exact ⟨Sum.inl i, v, g1, by rw [g6] at hu; exact hu.trans_le (himle v g1), by show (mu₁ i v)⁻¹ = p; rw [g3, inv_inv]⟩
  · rintro (i | i) (k | k) v v' hv hR hv' hR' h
    · obtain ⟨e1, e2⟩ := inj₁ i k v v' hv (hRa.trans_lt hR) hv' (hRa.trans_lt hR') (inv_injective h)
      exact ⟨by rw [e1], e2⟩
    · have g1 := (hin (Sum.inl i) v hv hR).1 rfl
      have g2 := ((hin (Sum.inr k) v' hv' hR').2 (by simp [inf])).2
      rw [h] at g1; linarith
    · have g1 := (hin (Sum.inl k) v' hv' hR').1 rfl
      have g2 := ((hin (Sum.inr i) v hv hR).2 (by simp [inf])).2
      rw [h] at g2; linarith
    · obtain ⟨e1, e2⟩ := inj₂ i k v v' hv (hRb.trans_lt hR) hv' (hRb.trans_lt hR') h
      exact ⟨by rw [e1], e2⟩
  · rintro (i | i) h
    · exact absurd rfl h
    · exact hh₂ i
  · obtain ⟨i⟩ := ne₁; exact ⟨Sum.inl i, rfl⟩
  · intro hh; obtain ⟨i⟩ := ne₂ hh; exact ⟨Sum.inr i, by simp [inf]⟩
  · obtain ⟨s₁, hs1, d₁⟩ := cov₁ R
    obtain ⟨s₂, hs2, d₂⟩ : ∃ r > 0, hole → ∀ x, x ≠ 0 → ‖x‖ < r → (H x).im ≠ 0 → ∃ i v, 0 < v.im ∧ R₂ < ‖v‖ ∧ R < ‖v‖ ∧ mu₂ i v = x := by
      by_cases hh : hole
      · obtain ⟨r, a, b⟩ := cov₂ hh R; exact ⟨r, a, fun _ => b⟩
      · exact ⟨1, one_pos, fun h => absurd h hh⟩
    have hε : 0 < min (min s₁ (1 / ρ₁)) (min s₂ ρ₂) := by positivity
    refine ⟨_, hε, fun p hp => ⟨fun h => ?_, fun hh h => ?_⟩⟩
    · have m1 : 1 / s₁ < ‖p‖ := (one_div_le_one_div_of_le hε ((min_le_left _ _).trans (min_le_left _ _))).trans_lt h
      have m2 : ρ₁ < ‖p‖ := by
        have := (one_div_le_one_div_of_le hε ((min_le_left _ _).trans (min_le_right _ _))).trans_lt h
        rwa [one_div_one_div] at this
      obtain ⟨b4, b5⟩ := near₁ p hp m2
      obtain ⟨i, v, g1, g2, g3, g4⟩ := d₁ p⁻¹ (inv_ne_zero b4) (hiv p s₁ hs1 m1) b5
      exact ⟨Sum.inl i, v, g1, g3, rfl, by show (mu₁ i v)⁻¹ = p; rw [g4, inv_inv]⟩
    · obtain ⟨b4, b5⟩ := near₂ p hp hh (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      obtain ⟨i, v, g1, g2, g3, g4⟩ := d₂ hh p b4 (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))) b5
      exact ⟨Sum.inr i, v, g1, g3, by simp [inf], g4⟩
  · rintro (i | i) ε hε
    · obtain ⟨T, hT⟩ := far₁ i ε hε
      refine ⟨max T R, fun v hv hvT => ⟨fun _ => ?_, fun h => absurd rfl h⟩⟩
      have b1 := hT v hv ((le_max_left _ _).trans_lt hvT)
      have b2 := (a₁ i v hv (hRa.trans_lt ((le_max_right _ _).trans_lt hvT))).1
      show 1 / ε < ‖(mu₁ i v)⁻¹‖
      rw [norm_inv, one_div]; exact (inv_lt_inv₀ hε (norm_pos_iff.2 b2)).2 b1
    · obtain ⟨T, hT⟩ := far₂ i ε hε
      exact ⟨T, fun v hv hvT => ⟨fun h => absurd h (by simp [inf]), fun _ => hT v hv hvT⟩⟩

variable {n : ℕ}

/-- Lemma 8.8 -/
theorem half_new (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0)
    (r1 : aa m x (-1) = 0) (r2 : bb m x (-1) = 0) (gi g0 : ℂ → ℂ)
    (hi : ∀ᶠ p in Bornology.cobounded ℂ, gi p ^ 2 = phi m x p) (hi' : Tendsto (fun p => gi p / p ^ (m * (n - 1))) (Bornology.cobounded ℂ) (𝓝 1))
    (h0 : zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), g0 p ^ 2 = phi m x p) (h0' : zc x = 0 → Tendsto (fun p => g0 p * p ^ m) (𝓝[≠] (0:ℂ)) (𝓝 (I ^ (n * m) * (∏ k, x k) ^ m))) :
    -- (1)
    (∀ Ω ∈ Comps (Up (pole x) (upot (phi m x) (pole x))), ∃ G Ψ : ℂ → ℂ,
      (∀ p ∈ Ω, HasDerivAt G (gp (upot (phi m x) (pole x)) p) p ∧ gp (upot (phi m x) (pole x)) p ^ 2 = phi m x p ∧
        (∀ v, FromZero (phi m x) (pole x) p v → ∃ s r : ℝ, (s = 1 ∨ s = -1) ∧ G p = s * v + r)) ∧
      MapsTo G Ω {z | 0 < z.im} ∧ MapsTo Ψ {z | 0 < z.im} Ω ∧ (∀ p ∈ Ω, Ψ (G p) = p) ∧ (∀ z ∈ {z : ℂ | 0 < z.im}, G (Ψ z) = z) ∧
      DifferentiableOn ℂ Ψ {z | 0 < z.im}) ∧
    -- (2)
    (Comps (Up (pole x) (upot (phi m x) (pole x)))).Finite ∧
    ∃ ε > 0, ∀ Ω ∈ Comps (Up (pole x) (upot (phi m x) (pole x))),
      Xor' (Ω ∩ {p : ℂ | 1 / ε < ‖p‖}).Nonempty (zc x = 0 ∧ (Ω ∩ {p : ℂ | 0 < ‖p‖ ∧ ‖p‖ < ε}).Nonempty) ∧
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (∀ p ∈ Ω, 1 / ε < ‖p‖ → gp (upot (phi m x) (pole x)) p = e * gi p) ∧
        (zc x = 0 → ∀ p ∈ Ω, 0 < ‖p‖ → ‖p‖ < ε → gp (upot (phi m x) (pole x)) p = e * g0 p) := by
  classical
  obtain ⟨⟨hB, ρ₁, ρ₂, M₀, M₁, H, h2, h12, hE, t1, t2⟩, -⟩ := area_main hn hm hx hx0 r2 r1
  have hP := pot_phi (by omega : m ≠ 0) hx hx0
  set u := upot (phi m x) (pole x) with hu
  obtain ⟨J, fJ, inf, sg, R, lam, hL, hsg, hinf, ⟨j₁, hj₁⟩, hj₂, hg, ⟨ε₀, hε₀, hnear⟩, hfar⟩ := ends_lines hP (fun p => Iff.rfl) h2 h12 hE t1 t2
  have hφsq : ∀ p ∈ Up (pole x) u, gp u p ^ 2 = phi m x p := fun p hp => by
    obtain ⟨r, hr, G', hG'⟩ := hP.pos hp; exact (hG' p (mem_ball_self hr)).2.2.1
  have hsq1 : ∀ j, (sg j : ℂ) ^ 2 = 1 := fun j => by rcases hsg j with h | h <;> rw [h] <;> norm_num
  -- `(dH/dp)² = φ` on a connected set near a pole, as it holds near a point of a line
  have hident : ∀ (D : Set ℂ), IsOpen D → IsPreconnected D → D ⊆ {p | ρ₁ < ‖p‖ ∨ (zc x = 0 ∧ p ≠ 0 ∧ ‖p‖ < ρ₂)} → ∀ j v, 0 < v.im → R < ‖v‖ → lam j v ∈ D →
      ContinuousOn (deriv H) D ∧ ∀ p ∈ D, deriv H p ^ 2 = phi m x p := by
    intro D hD hDc hDE j v hv hR hjD
    have hHd : DifferentiableOn ℂ H D := fun p hp => by obtain ⟨c, hc⟩ := hE.diff p (hDE hp); exact hc.differentiableAt.differentiableWithinAt
    have hH' := (hHd.deriv hD)
    have hφd : DifferentiableOn ℂ (phi m x) D := fun p hp => (hP.diff p (hE.sub p (hDE hp))).differentiableWithinAt
    refine ⟨hH'.continuousOn, ?_⟩
    refine ((hH'.pow 2).analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq (hφd.analyticOnNhd hD) hDc hjD ?_
    filter_upwards [hP.isOpen.mem_nhds (hL.up j v hv hR).1, hD.mem_nhds hjD] with p hp hpD
    obtain ⟨e, he, -, h3⟩ := hE.deriv_eq hP (hDE hpD) hp.2
    have he2 : (e:ℂ) ^ 2 = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
    show deriv H p ^ 2 = _
    rw [h3.deriv, mul_pow, he2, one_mul, hφsq p hp]
  have hv₀ : ∀ T : ℝ, ∃ v : ℂ, 0 < v.im ∧ T < ‖v‖ := fun T => ⟨((|T| + 1 : ℝ):ℂ) * I, by rw [imaI]; positivity, by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self T]⟩
  -- the sign of `dH/dp` against `g_∞`
  obtain ⟨κ₁, hκ₁, ev₁⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ᶠ p in Bornology.cobounded ℂ, deriv H p = κ * gi p := by
    obtain ⟨v, hv, hvR⟩ := hv₀ R
    obtain ⟨c1, c2⟩ := hident {p | ρ₁ < ‖p‖} (isOpen_lt continuous_const continuous_norm) (out_conn (h2.trans h12)) (fun p hp => Or.inl hp) j₁ v hv hvR ((hg j₁ v hv hvR).2.1 hj₁)
    have hD : {p : ℂ | ρ₁ < ‖p‖} ∈ Bornology.cobounded ℂ := cob_iff.2 ⟨ρ₁, fun p hp => hp⟩
    have hne : ∀ p : ℂ, ρ₁ < ‖p‖ → p ^ (m * (n - 1)) ≠ 0 := fun p hp => pow_ne_zero _ (norm_pos_iff.1 ((h2.trans h12).trans hp))
    obtain ⟨κ, hκ, ht⟩ := lim_sign cob_basis hD (q := fun p => deriv H p / p ^ (m * (n - 1))) (c1.div (by fun_prop) fun p hp => hne p hp) (by
      have := hi'.pow 2
      rw [one_pow] at this
      refine this.congr' ?_
      filter_upwards [hi, hD] with p h3 h4
      rw [div_pow, div_pow, h3, c2 p h4])
    have hκ2 : (κ:ℂ) ^ 2 = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
    refine ⟨κ, hκ, ?_⟩
    have h5 := sqrt_unique (l := Bornology.cobounded ℂ) (f := fun p => κ * deriv H p) (g := gi) (w := fun p => (p ^ (m * (n - 1)))⁻¹) (φ := phi m x) one_ne_zero
      (by filter_upwards [hD] with p hp; rw [mul_pow, hκ2, one_mul, c2 p hp]) hi
      (by have := ht.const_mul (κ:ℂ); rw [← sq, hκ2] at this; exact this.congr fun p => by rw [div_eq_mul_inv, mul_assoc]) (hi'.congr fun p => by rw [div_eq_mul_inv])
    filter_upwards [h5] with p hp
    rw [← hp]; linear_combination (-deriv H p) * hκ2
  -- the sign of `dH/dp` against `g_0`
  obtain ⟨κ₂, hκ₂, ev₂⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ (zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), deriv H p = κ * g0 p) := by
    by_cases hz : zc x = 0
    swap
    · exact ⟨1, Or.inl rfl, fun h => absurd h hz⟩
    obtain ⟨v, hv, hvR⟩ := hv₀ R
    obtain ⟨j₂, hj₂⟩ := hj₂ hz
    obtain ⟨c1, c2⟩ := hident {p | p ≠ 0 ∧ ‖p‖ < ρ₂} (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)) (pun_conn h2) (fun p hp => Or.inr ⟨hz, hp⟩) j₂ v hv hvR ((hg j₂ v hv hvR).2.2 hj₂)
    have hD : {p : ℂ | p ≠ 0 ∧ ‖p‖ < ρ₂} ∈ 𝓝[≠] (0:ℂ) := pun_iff.2 ⟨ρ₂, h2, fun p h h' => ⟨h, h'⟩⟩
    set a : ℂ := I ^ (n * m) * (∏ k, x k) ^ m with ha
    have ha0 : a ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ I_ne_zero) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ hk => ?_))
      have : k ∈ Finset.univ.filter fun k => x k = 0 := by simp [hk]
      rw [zc, Finset.card_eq_zero] at hz
      rw [hz] at this; simp at this
    obtain ⟨κ, hκ, ht⟩ := lim_sign pun_basis hD (q := fun p => deriv H p * p ^ m / a) ((c1.mul (by fun_prop)).div_const _) (by
      have := ((h0' hz).div_const a).pow 2
      rw [div_self ha0, one_pow] at this
      refine this.congr' ?_
      filter_upwards [h0 hz, hD] with p h3 h4
      rw [div_pow, div_pow, mul_pow, mul_pow (deriv H p), h3, c2 p h4])
    have hκ2 : (κ:ℂ) ^ 2 = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
    refine ⟨κ, hκ, fun _ => ?_⟩
    have h5 := sqrt_unique (l := 𝓝[≠] (0:ℂ)) (f := fun p => κ * deriv H p) (g := g0) (w := fun p => p ^ m) (φ := phi m x) ha0
      (by filter_upwards [hD] with p hp; rw [mul_pow, hκ2, one_mul, c2 p hp]) (h0 hz)
      (by have := ht.const_mul ((κ:ℂ) * a)
          rw [show (κ:ℂ) * a * κ = a by linear_combination a * hκ2] at this
          exact this.congr fun p => by field_simp) (h0' hz)
    filter_upwards [h5] with p hp
    rw [← hp]; linear_combination (-deriv H p) * hκ2
  obtain ⟨R', hR'⟩ := cob_iff.1 ev₁
  obtain ⟨r', hr', hr2⟩ : ∃ r > 0, zc x = 0 → ∀ p : ℂ, p ≠ 0 → ‖p‖ < r → deriv H p = κ₂ * g0 p := by
    by_cases h : zc x = 0
    · obtain ⟨r, hr, h1⟩ := pun_iff.1 (ev₂ h); exact ⟨r, hr, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  have hpm : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (a * b = 1 ∨ a * b = -1) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  refine ⟨fun Ω hΩ => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hL.comp hP hB hΩ
    obtain ⟨G, hG, hG2⟩ := hL.one hP hB j
    refine ⟨G, Ph (pole x) u R lam j, fun p hp => ⟨(hG p hp).1, hφsq p (comps_sub hΩ hp), fun v hv => ?_⟩, fun p hp => ?_, fun z hz => ⟨z, hz, rfl⟩, fun p hp => (hG p hp).2.2, fun z hz => hG2 z hz,
      fun z hz => (hL.ph hP hB j hz).2.2.1.differentiableAt.differentiableWithinAt⟩
    · have h3 : u p = |v.im| := upot_eq (fun δ g s t h h1 h2 => hx δ g s t h h1 h2) (hP.ne_zero (comps_sub hΩ hp)) hv
      have h4 := (hG p hp).2.1
      rw [h3] at h4
      rcases abs_choice v.im with h | h
      · refine ⟨1, (G p - v).re, Or.inl rfl, Complex.ext ?_ ?_⟩
        · simp
        · rw [h] at h4; simp [h4]
      · refine ⟨-1, (G p + v).re, Or.inr rfl, Complex.ext ?_ ?_⟩
        · simp
        · rw [h] at h4; simp [h4]
    · show 0 < (G p).im
      rw [(hG p hp).2.1]; exact (comps_sub hΩ hp).2
  · refine (Set.finite_range fun j => Ph (pole x) u R lam j '' {z : ℂ | 0 < z.im}).subset fun Ω hΩ => ?_
    obtain ⟨j, hj⟩ := hL.comp hP hB hΩ
    exact ⟨j, hj.symm⟩
  · have hε : 0 < min ε₀ (min r' (1 / (|R'| + 1))) := by positivity
    set ε := min ε₀ (min r' (1 / (|R'| + 1))) with hεd
    refine ⟨ε, hε, fun Ω hΩ => ?_⟩
    have hΩU := comps_sub hΩ
    obtain ⟨j, rfl⟩ := hL.comp hP hB hΩ
    -- a point of the component near a pole is on its line, with an unchanged sign
    have n₁ : ∀ p ∈ Ph (pole x) u R lam j '' {z : ℂ | 0 < z.im}, 1 / ε < ‖p‖ → inf j ∧ ∃ v, 0 < v.im ∧ R < ‖v‖ ∧ lam j v = p := by
      intro p hp hpε
      obtain ⟨k, v, b1, b2, b3, b4⟩ := (hnear p (hΩU hp)).1 ((one_div_le_one_div_of_le hε (min_le_left _ _)).trans_lt hpε)
      obtain ⟨z, hz, hzp⟩ := hp
      rw [← hL.ph_eq hP hB k b1 b2, ← hzp] at b4
      obtain ⟨e1, -⟩ := hL.ph_inj hP hB b1 hz b4
      subst e1
      rw [hL.ph_eq hP hB k b1 b2, hzp] at b4
      exact ⟨b3, v, b1, b2, b4⟩
    have n₂ : zc x = 0 → ∀ p ∈ Ph (pole x) u R lam j '' {z : ℂ | 0 < z.im}, ‖p‖ < ε → ¬ inf j ∧ ∃ v, 0 < v.im ∧ R < ‖v‖ ∧ lam j v = p := by
      intro hz0 p hp hpε
      obtain ⟨k, v, b1, b2, b3, b4⟩ := (hnear p (hΩU hp)).2 hz0 (hpε.trans_le (min_le_left _ _))
      obtain ⟨z, hz, hzp⟩ := hp
      rw [← hL.ph_eq hP hB k b1 b2, ← hzp] at b4
      obtain ⟨e1, -⟩ := hL.ph_inj hP hB b1 hz b4
      subst e1
      rw [hL.ph_eq hP hB k b1 b2, hzp] at b4
      exact ⟨b3, v, b1, b2, b4⟩
    obtain ⟨T, hT⟩ := hfar j ε hε
    obtain ⟨v, hv, hvT⟩ := hv₀ (max T R)
    have hvR : R < ‖v‖ := (le_max_right _ _).trans_lt hvT
    have hvΩ : lam j v ∈ Ph (pole x) u R lam j '' {z : ℂ | 0 < z.im} := ⟨v, hv, hL.ph_eq hP hB j hv hvR⟩
    have hTv := hT v hv ((le_max_left _ _).trans_lt hvT)
    refine ⟨?_, if inf j then sg j * κ₁ else sg j * κ₂, by split_ifs; exacts [hpm _ _ (hsg j) hκ₁, hpm _ _ (hsg j) hκ₂], fun p hp hpε => ?_, fun hz0 p hp hp0 hpε => ?_⟩
    · by_cases hj : inf j
      · exact Or.inl ⟨⟨_, hvΩ, hTv.1 hj⟩, fun ⟨hz0, p, hp, hp2⟩ => (n₂ hz0 p hp hp2.2).1 hj⟩
      · exact Or.inr ⟨⟨hinf j hj, _, hvΩ, norm_pos_iff.2 ((hg j v hv hvR).2.2 hj).1, hTv.2 hj⟩, fun ⟨p, hp, hp2⟩ => hj (n₁ p hp hp2).1⟩
    · obtain ⟨hj, v', c1, c2, c3⟩ := n₁ p hp hpε
      rw [if_pos hj]
      have h5 := (hg j v' c1 c2).1
      rw [c3] at h5
      rw [h5, hR' p ?_]
      · push_cast; ring
      · have h6 : ε ≤ 1 / (|R'| + 1) := (min_le_right _ _).trans (min_le_right _ _)
        have h7 : |R'| + 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; rw [le_div_iff₀ (by positivity)] at h6; linarith
        have := le_abs_self R'; linarith
    · obtain ⟨hj, v', c1, c2, c3⟩ := n₂ hz0 p hp hpε
      rw [if_neg hj]
      have h5 := (hg j v' c1 c2).1
      rw [c3] at h5
      rw [h5, hr2 hz0 p (norm_pos_iff.1 hp0) (hpε.trans_le ((min_le_right _ _).trans (min_le_left _ _)))]
      push_cast; ring

#print axioms half_new
end MilnorFibres.HalfPlanes
