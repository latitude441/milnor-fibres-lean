/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.AreaMain

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Proposition 8.9.

HAND PROOF

Proposition 8.9. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

For small $\eps$ let $\mathcal D=\{\eps\le|p|\le1/\eps\}$ if $0\in\mathcal P$, and $\mathcal D=\{|p|\le1/\eps\}$ otherwise. On $\Omega_j$ let $F_j$ be the branch of $F$ with $dF_j=g_jdp$, and let $E_j=B-\eps_jF_j$, a holomorphic function with $E_j'=S-\eps_jg_j$. As $d(\Im E_j\,d\Re E_j)=-|E_j'|^2dA$, Stokes' theorem gives
\[
\int_{\Omega_j\cap\mathcal D}|S-\eps_jg_j|^2dA=-\int_{\beta_j}\Im E_j\,d\Re E_j-\int_{\gamma_j}\Im E_j\,d\Re E_j,
\]
where $\beta_j$ is the part of the oriented boundary in $\{u=0\}$ and $\gamma_j$ the part on the circles that bound $\mathcal D$.

On $\beta_j$ we have $\Im F_j=0$, so $\Im E_j=\Im B$ and $d\Re E_j=d\Re B-\eps_jdF_j$. Each edge of $\{u=0\}$ occurs twice in the sum over $j$, with opposite orientations. So $\sum_j\int_{\beta_j}\Im B\,d\Re B=0$, and
\[
-\sum_j\int_{\beta_j}\Im E_j\,d\Re E_j=\Im\sum_j\eps_j\int_{\beta_j}B\,dF_j=-\Im\sum_j\eps_j\int_{\gamma_j}B\,dF_j
\]
by Cauchy's theorem. By Lemma 8.8 $\eps_jdF_j$ is $g_\infty dp$ on the circle $|p|=1/\eps$ and $g_0dp$ on the circle $|p|=\eps$. So the last expression is
\[
\begin{aligned}
-\Im\Bigl(\int_{|p|=1/\eps}Bg_\infty dp-\int_{|p|=\eps}Bg_0dp\Bigr)&=-\Im\bigl(2\pi\ii(\Res_0(Bg_\infty)-\Res_0(Bg_0))\bigr)\\
&=2\pi\Re A_0(x),
\end{aligned}
\]
without the terms with $g_0$ if $0\notin\mathcal P$. On $\gamma_j$ at $|p|=1/\eps$ we have $E_j'=S-g_\infty=O(|p|^{-2})$, because $r_2=0$ and the terms with the $a_k$ start at $p^{-2}$. So $E_j$ is bounded there and the integral of $\Im E_jd\Re E_j$ is $O(\eps)$. At $|p|=\eps$ we have $E_j'=S-g_0=O(1)$, because $r_1=0$, and again the integral is $O(\eps)$. For $\eps\to0$ we get (8.6). If the left side is $0$, then $S^2=g_j^2=\phi_x$ on $\Omega_j$.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLZ1.area` (Proposition 8.9). The sum over the components is a convergent sum. The branches `g_∞` and `g_0` are any functions with the right squares and leading terms; the signs `ε_j` are those of Lemma 8.8. `φ_x = S²` is stated outside the pole.
  AI reader verdict: SAME, Proposition 8.9: The area formula with the signs, Re A_0 >= 0, and the case Re A_0 = 0, for each m >= 1. That the integrand is integrable on each component is not a clause; the Lean integral of a function that is not integrable is 0. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

theorem im_null : volume {z : ℂ | z.im = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.imLm) (fun h => by
    have : I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
    simp at this)
  convert h using 2
  ext z; simp

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

/-- the graph `{u = 0}` has area zero -/
theorem level_null (h : Pot φ Pole u) : volume {p | p ∉ Pole ∧ φ p ≠ 0 ∧ u p = 0} = 0 := by
  refine measure_null_of_locally_null _ fun p₀ hp₀ => ?_
  obtain ⟨r, hr, G, γ, hG⟩ := h.loc p₀ hp₀.1 hp₀.2.1
  have hb : ball p₀ r ∈ 𝓝 p₀ := ball_mem_nhds _ hr
  have g0 := hG p₀ (mem_ball_self hr)
  have hγ0 : ∀ q ∈ ball p₀ r, γ q ≠ 0 := fun q hq h0 => by
    have := hG q hq; exact this.2.1 (by rw [← this.2.2.2.1, h0]; simp)
  have hs : HasStrictDerivAt G (γ p₀) p₀ := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (by filter_upwards [hb] with q hq using (hG q hq).2.2.1) g0.2.2.2.2.1.continuousAt
  let e := (hs.hasStrictFDerivAt_equiv (hγ0 p₀ (mem_ball_self hr))).toOpenPartialHomeomorph G
  have he : ∀ q, e q = G q := fun q => rfl
  have hes : p₀ ∈ e.source := (hs.hasStrictFDerivAt_equiv (hγ0 p₀ (mem_ball_self hr))).mem_toOpenPartialHomeomorph_source
  let t : Set ℂ := {p | p ∉ Pole ∧ φ p ≠ 0 ∧ u p = 0} ∩ (ball p₀ r ∩ e.source)
  refine ⟨t, inter_mem_nhdsWithin _ (inter_mem hb (e.open_source.mem_nhds hes)), ?_⟩
  have h1 : volume (e '' t) = 0 := by
    refine measure_mono_null ?_ im_null
    rintro _ ⟨q, hq, rfl⟩
    have h2 := (hG q hq.2.1).2.2.2.2.2
    rw [hq.1.2.2] at h2
    exact abs_eq_zero.1 h2.symm
  have h2 : DifferentiableOn ℝ e.symm (e '' t) := by
    rintro _ ⟨q, hq, rfl⟩
    have hqs : q ∈ e.source := hq.2.2
    have h3 := e.hasDerivAt_symm (e.map_source hqs) (hγ0 q hq.2.1) (by rw [e.left_inv hqs]; exact (hG q hq.2.1).2.2.1)
    exact (h3.differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have h3 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h2 h1
  refine measure_mono_null (fun q hq => ?_) h3
  exact ⟨e q, ⟨q, hq, rfl⟩, e.left_inv hq.2.2⟩

theorem up_compl_null {n m : ℕ} (hm : m ≠ 0) (x : Fin n → ℂ) (h : Pot (phi m x) (pole x) u) :
    volume (Up (pole x) u)ᶜ = 0 := by
  have hf : (({0} : Set ℂ) ∪ range x ∪ range (fun k => - x k)).Finite :=
    ((finite_singleton _).union (finite_range _)).union (finite_range _)
  refine measure_mono_null (t := (({0} : Set ℂ) ∪ range x ∪ range (fun k => - x k)) ∪ {p | p ∉ pole x ∧ phi m x p ≠ 0 ∧ u p = 0}) ?_
    (measure_union_null (hf.measure_zero _) (level_null h))
  intro p hp
  by_cases h0 : p = 0
  · left; left; left; exact h0
  have h1 : p ∉ pole x := fun h => h0 h.1
  by_cases h2 : phi m x p = 0
  · left
    obtain ⟨k, hk⟩ := (phi_eq_zero_iff hm x h0).1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h | h
    · left; right; exact ⟨k, h.symm⟩
    · right; exact ⟨k, h.symm⟩
  · right
    refine ⟨h1, h2, le_antisymm (not_lt.1 fun h3 => hp ⟨h1, h3⟩) (h.nonneg h1)⟩

/-- the set of the components `Ω_j` of an open set -/
def Comps (U : Set ℂ) : Set (Set ℂ) := {Ω | ∃ p ∈ U, Ω = connectedComponentIn U p}

theorem comps_open {U : Set ℂ} (hU : IsOpen U) {Ω : Set ℂ} (h : Ω ∈ Comps U) : IsOpen Ω := by
  obtain ⟨p, hp, rfl⟩ := h; exact hU.connectedComponentIn

theorem comps_sub {U : Set ℂ} {Ω : Set ℂ} (h : Ω ∈ Comps U) : Ω ⊆ U := by
  obtain ⟨p, hp, rfl⟩ := h; exact connectedComponentIn_subset _ _

theorem comps_conn {U : Set ℂ} {Ω : Set ℂ} (h : Ω ∈ Comps U) : IsPreconnected Ω := by
  obtain ⟨p, hp, rfl⟩ := h; exact isPreconnected_connectedComponentIn

theorem comps_ne {U : Set ℂ} {Ω : Set ℂ} (h : Ω ∈ Comps U) : Ω.Nonempty := by
  obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, mem_connectedComponentIn hp⟩

theorem comps_disj {U : Set ℂ} {Ω Ω' : Set ℂ} (h : Ω ∈ Comps U) (h' : Ω' ∈ Comps U) (hne : Ω ≠ Ω') : Disjoint Ω Ω' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  rw [Set.disjoint_left]
  intro z h1 h2
  exact hne ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)

theorem comps_union {U : Set ℂ} : ⋃ Ω : Comps U, (Ω : Set ℂ) = U := by
  ext p; simp only [mem_iUnion]
  constructor
  · rintro ⟨Ω, h⟩; exact comps_sub Ω.2 h
  · intro h; exact ⟨⟨_, p, h, rfl⟩, mem_connectedComponentIn h⟩

theorem comps_countable {U : Set ℂ} (hU : IsOpen U) : Countable (Comps U) := by
  have : (Comps U).PairwiseDisjoint id := fun a ha b hb hne => comps_disj ha hb hne
  exact (this.countable_of_isOpen (fun Ω h => comps_open hU h) (fun Ω h => comps_ne h)).to_subtype

theorem sqrt_unique {l : Filter ℂ} {f g w φ : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (hf : ∀ᶠ p in l, f p ^ 2 = φ p) (hg : ∀ᶠ p in l, g p ^ 2 = φ p)
    (tf : Tendsto (fun p => f p * w p) l (𝓝 a)) (tg : Tendsto (fun p => g p * w p) l (𝓝 a)) : ∀ᶠ p in l, f p = g p := by
  have h2 : a + a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha
  filter_upwards [hf, hg, (tf.add tg).eventually_ne h2] with p h1 h3 h4
  have h5 : (f p - g p) * (f p + g p) = 0 := by ring_nf; rw [h1, h3]; ring
  rcases mul_eq_zero.1 h5 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd (by rw [← add_mul, h, zero_mul]) h4

variable {n : ℕ}

theorem De_diff (M : ℤ) (a : ℤ → ℂ) {p : ℂ} (hp : p ≠ 0) : DifferentiableAt ℂ (De M a) p := by
  unfold De
  exact DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul (differentiableAt_zpow.2 (Or.inl hp))

theorem mul_De' (M : ℤ) (a : ℤ → ℂ) {p : ℂ} (hp : p ≠ 0) : p * De M a p = Lp (Finset.Icc (-M) M) (fun i => a (i - 1)) p := by
  unfold De Lp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_sub_one₀ hp]; field_simp

theorem aa_low_val {m : ℕ} (x : Fin n → ℂ) (hz : zc x = 0) : aa m x (-(m:ℤ)) = I ^ (n * m) * (∏ k, x k) ^ m := by
  unfold aa
  rw [if_pos ⟨le_rfl, hz⟩, neg_add_cancel, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, DNPOS.vseries_const, Finset.prod_pow]

theorem tend_inf (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) {er₁ : ℂ → ℂ} {C₁ : ℝ}
    (s1 : ∀ᶠ p in Bornology.cobounded ℂ, ‖er₁ p‖ ≤ C₁ * ‖p‖⁻¹ ^ (m * (n - 1) + 3)) :
    Tendsto (fun p => (De (MM n m) (fun k => scx m x k + e1x m x k) p + er₁ p) * (p ^ (m * (n - 1)))⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  set N := m * (n - 1) with hN
  have nz : ∀ᶠ p in Bornology.cobounded ℂ, p ≠ 0 := Bornology.eventually_ne_cobounded 0
  have hMN : ((N:ℤ) + 1) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have hMm : (-((m - 1 : ℕ) : ℤ)) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have t1 := Lp_top (Finset.Icc (-(MM n m)) (MM n m)) (fun i => scx m x (i - 1) + e1x m x (i - 1)) (K := (N:ℤ) + 1) hMN
    (fun i _ h => by
      have h' : (N:ℤ) < i - 1 := by omega
      unfold scx e1x; rw [if_pos (by omega), bb_high m x h', if_neg (by omega)]; simp)
  have e : scx m x ((N:ℤ) + 1 - 1) + e1x m x ((N:ℤ) + 1 - 1) = 1 := by
    unfold scx e1x; rw [if_pos (by omega), if_neg (by omega), add_sub_cancel_right, add_zero]; exact bb_top hn m x
  simp only [e] at t1
  have t2 : Tendsto (fun p => er₁ p * (p ^ N)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℂ => |C₁| * ‖p⁻¹‖) ?_ (by simpa using (tendsto_inv_cob.norm.const_mul |C₁|))
    filter_upwards [s1, (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_ge_atTop 1)] with p hp h1
    have hi : ‖p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hi0 : 0 ≤ ‖p‖⁻¹ := by positivity
    rw [norm_mul, norm_inv, norm_inv, norm_pow, ← inv_pow]
    calc ‖er₁ p‖ * ‖p‖⁻¹ ^ N ≤ (|C₁| * ‖p‖⁻¹ ^ (N + 3)) * 1 := by
          refine mul_le_mul (hp.trans (by gcongr; exact le_abs_self _)) (pow_le_one₀ hi0 hi) (by positivity) (by positivity)
      _ ≤ |C₁| * ‖p‖⁻¹ := by
          rw [mul_one]; gcongr
          calc ‖p‖⁻¹ ^ (N + 3) ≤ ‖p‖⁻¹ ^ 1 := pow_le_pow_of_le_one hi0 hi (by omega)
            _ = _ := pow_one _
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine t3.congr' ?_
  filter_upwards [nz] with p hp
  rw [← mul_De' (MM n m) (fun k => scx m x k + e1x m x k) hp, add_mul]
  congr 1
  rw [show ((N:ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ]; field_simp

theorem tend_zero (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) (hz : zc x = 0) {er₂ : ℂ → ℂ} {C₂ : ℝ}
    (s2 : ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖er₂ p‖ ≤ C₂ * ‖p‖ ^ (m * (n - 1) + 1)) :
    Tendsto (fun p => (De (MM n m) (fun k => scx m x k + e2x m x k) p + er₂ p) * p ^ m) (𝓝[≠] (0:ℂ)) (𝓝 (I ^ (n * m) * (∏ k, x k) ^ m)) := by
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  set N := m * (n - 1) with hN
  have nz : ∀ᶠ p in Bornology.cobounded ℂ, p ≠ 0 := Bornology.eventually_ne_cobounded 0
  have hMN : ((N:ℤ) + 1) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have hMm : (-((m - 1 : ℕ) : ℤ)) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have ha0 := aa_low_val (m := m) x hz
  have t1 := Lp_bot (Finset.Icc (-(MM n m)) (MM n m)) (fun i => scx m x (i - 1) + e2x m x (i - 1)) (K := (-((m - 1 : ℕ) : ℤ))) hMm
    (fun i _ h => by
      have h' : i - 1 < -(m:ℤ) := by omega
      unfold scx e2x; rw [if_neg (by omega), aa_low m x h', if_neg (by omega)]; simp)
  have e : scx m x (-((m - 1 : ℕ) : ℤ) - 1) + e2x m x (-((m - 1 : ℕ) : ℤ) - 1) = I ^ (n * m) * (∏ k, x k) ^ m := by
    rw [show -((m - 1 : ℕ) : ℤ) - 1 = -(m:ℤ) by omega]
    unfold scx e2x; rw [if_neg (by omega), if_neg (by omega), add_zero, ha0]
  simp only [e] at t1
  have t2 : Tendsto (fun p => er₂ p * p ^ m) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have hid : Tendsto (fun p : ℂ => p) (𝓝[≠] (0:ℂ)) (𝓝 0) := nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun p : ℂ => |C₂| * ‖p‖) ?_ (by simpa using (hid.norm.const_mul |C₂|))
    filter_upwards [s2, pun_iff.2 ⟨1, one_pos, fun p _ h => h.le⟩] with p hp h1
    rw [norm_mul, norm_pow]
    calc ‖er₂ p‖ * ‖p‖ ^ m ≤ (|C₂| * ‖p‖ ^ (N + 1)) * 1 := by
          refine mul_le_mul (hp.trans (by gcongr; exact le_abs_self _)) (pow_le_one₀ (norm_nonneg _) h1) (by positivity) (by positivity)
      _ ≤ |C₂| * ‖p‖ := by
          rw [mul_one]; gcongr
          calc ‖p‖ ^ (N + 1) ≤ ‖p‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) h1 (by omega)
            _ = _ := pow_one _
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine t3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp : p ≠ 0 := hp
  rw [← mul_De' (MM n m) (fun k => scx m x k + e2x m x k) hp, add_mul]
  congr 1
  rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
  have : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [this]; ring

/-- the branches `g_∞` and `g_0` exist -/
theorem exists_branches (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) : ∃ gi g0 : ℂ → ℂ,
    (∀ᶠ p in Bornology.cobounded ℂ, gi p ^ 2 = phi m x p) ∧ Tendsto (fun p => gi p / p ^ (m * (n - 1))) (Bornology.cobounded ℂ) (𝓝 1) ∧
    (zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), g0 p ^ 2 = phi m x p) ∧ (zc x = 0 → Tendsto (fun p => g0 p * p ^ m) (𝓝[≠] (0:ℂ)) (𝓝 (I ^ (n * m) * (∏ k, x k) ^ m))) := by
  obtain ⟨R₀, hR₀, C, hC, er, er', h⟩ := ends_infty (by omega : 1 ≤ n) m x
  have ev : ∀ᶠ p in Bornology.cobounded ℂ, R₀ < ‖p‖ := cob_iff.2 ⟨R₀, fun p hp => hp⟩
  have i1 : ∀ᶠ p in Bornology.cobounded ℂ, (De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p) ^ 2 = phi m x p := by
    filter_upwards [ev] with p hp
    have := (h p hp).2.2.2.2; rwa [main_inf hn] at this
  have i2 := tend_inf hn hm x (er₁ := er') (C₁ := C) (ev.mono fun p hp => (h p hp).2.2.1)
  by_cases hz : zc x = 0
  · obtain ⟨r, hr, C', hC', e, e', h'⟩ := ends_zero m (m * (n - 1)) x (fun k h => (zc_pos_iff x).2 ⟨k, h⟩ hz)
    have ev' : ∀ᶠ p in 𝓝[≠] (0:ℂ), p ≠ 0 ∧ ‖p‖ < r := pun_iff.2 ⟨r, hr, fun p h0 hp => ⟨h0, hp⟩⟩
    refine ⟨_, fun p => De (MM n m) (fun k => scx m x k + e2x m x k) p + e' p, i1, i2.congr fun p => (div_eq_mul_inv _ _).symm, fun _ => ?_, fun _ =>
      tend_zero hn hm x hz (C₂ := C') (ev'.mono fun p hp => (h' p hp.1 hp.2).2.2.1)⟩
    filter_upwards [ev'] with p hp
    have := (h' p hp.1 hp.2).2.2.2.2; rwa [main_zer hn m x hz] at this
  · exact ⟨_, fun _ => 0, i1, i2.congr fun p => (div_eq_mul_inv _ _).symm, fun h => absurd h hz, fun h => absurd h hz⟩

theorem area (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0)
    (r1 : aa m x (-1) = 0) (r2 : bb m x (-1) = 0) (gi g0 : ℂ → ℂ)
    (hi : ∀ᶠ p in Bornology.cobounded ℂ, gi p ^ 2 = phi m x p) (hi' : Tendsto (fun p => gi p / p ^ (m * (n - 1))) (Bornology.cobounded ℂ) (𝓝 1))
    (h0 : zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), g0 p ^ 2 = phi m x p) (h0' : zc x = 0 → Tendsto (fun p => g0 p * p ^ m) (𝓝[≠] (0:ℂ)) (𝓝 (I ^ (n * m) * (∏ k, x k) ^ m))) :
    ∃ ε : Set ℂ → ℝ, (∀ Ω ∈ Comps (Up (pole x) (upot (phi m x) (pole x))), ε Ω = 1 ∨ ε Ω = -1) ∧
      (∀ᶠ p in Bornology.cobounded ℂ, ∀ Ω ∈ Comps (Up (pole x) (upot (phi m x) (pole x))), p ∈ Ω → gp (upot (phi m x) (pole x)) p = ε Ω * gi p) ∧
      (zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), ∀ Ω ∈ Comps (Up (pole x) (upot (phi m x) (pole x))), p ∈ Ω → gp (upot (phi m x) (pole x)) p = ε Ω * g0 p) ∧
      HasSum (fun Ω : Comps (Up (pole x) (upot (phi m x) (pole x))) =>
        ∫ p in (Ω : Set ℂ), ‖De (MM n m) (scx m x) p - ε Ω * gp (upot (phi m x) (pole x)) p‖ ^ 2) (2 * Real.pi * (A0 m x).re) ∧
      0 ≤ (A0 m x).re ∧ ((A0 m x).re = 0 → ∀ p, p ∉ pole x → phi m x p = De (MM n m) (scx m x) p ^ 2) := by
  classical
  obtain ⟨-, σ, hσ, ⟨er₁, C₁, s1⟩, s2, hint, hA⟩ := area_main hn hm hx hx0 r2 r1
  have hP := pot_phi (by omega : m ≠ 0) hx hx0
  set u := upot (phi m x) (pole x) with hu
  set U := Up (pole x) u with hU
  have hUo : IsOpen U := hP.isOpen
  set N := m * (n - 1) with hN
  have hmN : m ≤ N := Nat.le_mul_of_pos_right _ (by omega)
  have hconst : ∀ Ω ∈ Comps U, ∀ p ∈ Ω, ∀ q ∈ Ω, σ p = σ q := by
    intro Ω hΩ p hp q hq
    have o : ∀ c : ℝ, IsOpen {z | z ∈ U ∧ σ z = c} := fun c => isOpen_iff_mem_nhds.2 fun z hz => by
      filter_upwards [hUo.mem_nhds hz.1, (hσ z hz.1).2] with w h1 h2 using ⟨h1, h2.trans hz.2⟩
    have hd : Disjoint {z | z ∈ U ∧ σ z = 1} {z | z ∈ U ∧ σ z = -1} := by
      rw [Set.disjoint_left]; rintro z ⟨-, h1⟩ ⟨-, h2⟩; rw [h1] at h2; norm_num at h2
    have hc : Ω ⊆ {z | z ∈ U ∧ σ z = 1} ∪ {z | z ∈ U ∧ σ z = -1} := fun z hz => by
      have hz' := comps_sub hΩ hz
      rcases (hσ z hz').1 with h | h
      · exact Or.inl ⟨hz', h⟩
      · exact Or.inr ⟨hz', h⟩
    rcases hc hp with h | h
    · have := (comps_conn hΩ).subset_left_of_subset_union (o 1) (o (-1)) hd hc ⟨p, hp, h⟩
      rw [h.2, (this hq).2]
    · have := (comps_conn hΩ).subset_right_of_subset_union (o 1) (o (-1)) hd hc ⟨p, hp, h⟩
      rw [h.2, (this hq).2]
  let ε : Set ℂ → ℝ := fun Ω => if h : Ω.Nonempty then σ h.some else 1
  have hε : ∀ Ω ∈ Comps U, ∀ p ∈ Ω, ε Ω = σ p := by
    intro Ω hΩ p hp
    have hn : Ω.Nonempty := ⟨p, hp⟩
    have : ε Ω = σ hn.some := dif_pos hn
    rw [this]
    exact hconst Ω hΩ _ hn.some_mem _ hp
  have hsg : ∀ Ω ∈ Comps U, ∀ p ∈ Ω, sg (pole x) u σ p = ε Ω * gp u p := by
    intro Ω hΩ p hp
    rw [sg, if_pos (comps_sub hΩ hp), hε Ω hΩ p hp]
  have hε1 : ∀ Ω ∈ Comps U, ε Ω = 1 ∨ ε Ω = -1 := by
    intro Ω hΩ
    obtain ⟨p, hp⟩ := comps_ne hΩ
    rw [hε Ω hΩ p hp]; exact (hσ p (comps_sub hΩ hp)).1
  have flip : ∀ Ω ∈ Comps U, ∀ {a b : ℂ}, (ε Ω : ℂ) * a = b → a = ε Ω * b := by
    intro Ω hΩ a b h
    rw [← h]; rcases hε1 Ω hΩ with h | h <;> rw [h] <;> simp
  have nz : ∀ᶠ p in Bornology.cobounded ℂ, p ≠ 0 := Bornology.eventually_ne_cobounded 0
  have hMN : ((N:ℤ) + 1) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have hMm : (-((m - 1 : ℕ) : ℤ)) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have E1 : ∀ᶠ p in Bornology.cobounded ℂ, De (MM n m) (fun k => scx m x k + e1x m x k) p + er₁ p = gi p := by
    refine sqrt_unique (w := fun p => (p ^ N)⁻¹) one_ne_zero (s1.mono fun p hp => hp.2.1) hi (tend_inf hn hm x (s1.mono fun p hp => hp.1)) (hi'.congr fun p => div_eq_mul_inv _ _)
  have E2 : zc x = 0 → ∃ er₂ : ℂ → ℂ, (∀ᶠ p in 𝓝[≠] (0:ℂ), 0 < u p → sg (pole x) u σ p = De (MM n m) (fun k => scx m x k + e2x m x k) p + er₂ p) ∧
      ∀ᶠ p in 𝓝[≠] (0:ℂ), De (MM n m) (fun k => scx m x k + e2x m x k) p + er₂ p = g0 p := by
    intro hz
    obtain ⟨er₂, C₂, s2⟩ := s2 hz
    refine ⟨er₂, s2.mono fun p hp => hp.2.2, ?_⟩
    have ha0 : aa m x (-(m:ℤ)) = I ^ (n * m) * (∏ k, x k) ^ m := by
      unfold aa
      rw [if_pos ⟨le_rfl, hz⟩, neg_add_cancel, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, DNPOS.vseries_const, Finset.prod_pow]
    refine sqrt_unique (w := fun p => p ^ m) (by rw [← ha0]; exact aa_bot m x hz) (s2.mono fun p hp => hp.2.1) (h0 hz) (tend_zero hn hm x hz (s2.mono fun p hp => hp.1)) (h0' hz)
  have hUn : volume Uᶜ = 0 := up_compl_null (by omega) x hP
  have hsum : HasSum (fun Ω : Comps U => ∫ p in (Ω : Set ℂ), Fd m x σ p) (2 * Real.pi * (A0 m x).re) := by
    haveI := comps_countable hUo
    have := hasSum_integral_iUnion (μ := volume) (f := Fd m x σ) (s := fun Ω : Comps U => (Ω : Set ℂ))
      (fun Ω => (comps_open hUo Ω.2).measurableSet) (fun a b hab => comps_disj a.2 b.2 fun h => hab (Subtype.ext h)) hint.integrableOn
    rw [comps_union, setIntegral_eq_integral_of_ae_compl_eq_zero, hA] at this
    · exact this
    · have : ∀ᵐ p : ℂ, p ∈ U := by rw [ae_iff]; exact hUn
      filter_upwards [this] with p h1 h2 using absurd h1 h2
  have hnn : 0 ≤ ∫ p, Fd m x σ p := integral_nonneg fun p => by unfold Fd; positivity
  refine ⟨ε, hε1, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [E1, s1] with p h1 h2 Ω hΩ hp
    exact flip Ω hΩ (by rw [← hsg Ω hΩ p hp, h2.2.2 (comps_sub hΩ hp).2, h1])
  · intro hz
    obtain ⟨er₂, a1, a2⟩ := E2 hz
    filter_upwards [a1, a2] with p h1 h2 Ω hΩ hp
    exact flip Ω hΩ (by rw [← hsg Ω hΩ p hp, h1 (comps_sub hΩ hp).2, h2])
  · convert hsum using 2 with Ω
    refine setIntegral_congr_fun (comps_open hUo Ω.2).measurableSet fun p hp => ?_
    simp only [Fd]; rw [hsg Ω Ω.2 p hp]
  · rw [hA] at hnn; exact nonneg_of_mul_nonneg_right hnn (by positivity)
  · intro hz
    rw [hz, mul_zero] at hA
    have h1 : Fd m x σ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (fun p => by unfold Fd; positivity) hint).1 hA
    have hUp : ∀ p ∈ U, p ≠ 0 ∨ zc x ≠ 0 := fun p hp => by
      by_contra h; push Not at h; exact hp.1 h
    have hsc : ∀ p, p ∉ pole x → ContinuousAt (De (MM n m) (scx m x)) p := by
      intro p hp
      refine De_cont _ _ ?_
      by_cases h0 : p = 0
      · right
        intro k hk
        by_contra hc
        have hz : zc x ≠ 0 := fun h => hp ⟨h0, h⟩
        apply hk; unfold scx; rw [if_neg hc, aa_zero m x k ((zc_pos_iff x).1 hz)]
      · exact Or.inl h0
    have h2 : EqOn (De (MM n m) (scx m x)) (sg (pole x) u σ) U := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hUo (fun p hp => (hsc p hp.1).continuousWithinAt)
        (fun p hp => ((sg_meas hP hσ).2.2.2 p hp).2.continuousAt.continuousWithinAt)
      refine ae_restrict_of_ae ?_
      filter_upwards [h1] with p hp
      have : ‖De (MM n m) (scx m x) p - sg (pole x) u σ p‖ ^ 2 = 0 := hp
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    have hsqU : ∀ p ∈ U, phi m x p = De (MM n m) (scx m x) p ^ 2 := fun p hp => by
      rw [h2 hp]; exact (((sg_meas hP hσ).2.2.2 p hp).1).symm
    obtain ⟨p₀, hp₀, hp₀0⟩ : ∃ p₀ ∈ U, p₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : (univ : Set ℂ) ⊆ Uᶜ ∪ {0} := fun p _ => by
        by_cases h : p ∈ U
        · exact Or.inr (hcon p h)
        · exact Or.inl h
      have h3 := measure_mono_null this (measure_union_null hUn (measure_singleton _))
      exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h3
    have ho : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have a1 : AnalyticOnNhd ℂ (phi m x) ({0}ᶜ) := DifferentiableOn.analyticOnNhd (fun p hp => (phi_differentiableAt m x fun h => hp h.1).differentiableWithinAt) ho
    have a2 : AnalyticOnNhd ℂ (fun p => De (MM n m) (scx m x) p ^ 2) ({0}ᶜ) := DifferentiableOn.analyticOnNhd (fun p hp => ((De_diff _ _ hp).pow 2).differentiableWithinAt) ho
    have hpre : IsPreconnected ({0}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
    have h4 := a1.eqOn_of_preconnected_of_eventuallyEq a2 hpre hp₀0 (by filter_upwards [hUo.mem_nhds hp₀] with q hq using hsqU q hq)
    intro p hp
    by_cases h0 : p = 0
    · subst h0
      have c1 : Tendsto (phi m x) (𝓝[≠] (0:ℂ)) (𝓝 (phi m x 0)) := (phi_differentiableAt m x hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have c2 : Tendsto (fun p => De (MM n m) (scx m x) p ^ 2) (𝓝[≠] (0:ℂ)) (𝓝 (De (MM n m) (scx m x) 0 ^ 2)) := ((hsc 0 hp).pow 2).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (c1.congr' (by filter_upwards [self_mem_nhdsWithin] with q hq using h4 hq)) c2
    · exact h4 h0

end PLZ1
