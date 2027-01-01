/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsOpenRegS

@[expose] public section

/-!
# The continuation of flat fields along a path, and a convex neighbourhood of a ray

HAND PROOF.
1. (`St`) A state of the continuation is a convex open set `U` of regular points with the flat fields `Φ_j` of level `m` and `L_j` of level `-m` on `U`, with constant pairings, and the solutions `W_j` of the ordinary equation along the path `c` on `[0, S)` that agree with `Φ_j(c(t))` on the last interval `[T, S)`.
2. (`St.step`) Let `T < T' < S`, and let `U'` be a convex open set of regular points that contains `c(t)` for `T' ≤ t < S'`. On `U'` there are flat fields with the given values at `c(T')`. On the convex set `U ∩ U'` they agree with the old ones by uniqueness. So the pairings, the conditions on `L_j` and the equation for `W_j` go over to `U'`, and the state extends to `[T', S')`.
3. (`St.reach`) Let the path be regular on `[0, 1)`. The set of the times that a state reaches contains `0`. If it did not contain some `t`, let `s` be the least upper bound of the reached times below `t`. A ball of regular points round `c(s)` contains the path near `s`, so step 2 gives a state across `s`. This is a contradiction. So the continuation reaches a last interval that ends at `1`, in a given convex set.
4. (`ray_convex`) Let `x + sv` be regular for `0 < s ≤ δ`. Each root form `g` is not `0` on this segment. If `g(x) ≠ 0`, take `a = 1/g(x)`; if `g(x) = 0`, take `a = 1/g(v)`. Then the real part of `a g(x + sv)` is positive for small `s`. There are finitely many roots, so the set of the points with all these real parts positive is open, convex, contains only regular points, and contains the start of the segment.

FIDELITY. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- The state of the continuation along the path `c`: fields on `U`, where `c` stays for the times in `[T, S)`. -/
structure St {ι : Type} (m : ℕ) (c : ℝ → CV n) (W0 : ι → CV n) (P : ι → ι → ℂ) (T S : ℝ) (U : Set (CV n)) (Φ L : ι → CV n → CV n) (W : ι → ℝ → CV n) : Prop where
  T0 : 0 ≤ T
  TS : T < S
  S1 : S ≤ 1
  op : IsOpen U
  cv : Convex ℝ U
  rg : U ⊆ RegS n
  inU : ∀ t ∈ Ico T S, c t ∈ U
  fl : ∀ j, IsFl 1 m (Φ j) U
  dl : ∀ j, IsFl (-1) m (L j) U
  ne : ∀ j, ∀ z ∈ U, L j z ≠ 0
  hv : ∀ j, HVon m (L j) U
  bpc : ∀ i j, ∀ z ∈ U, bp (L i z) (Φ j z) = P i j
  w0 : ∀ j, W j 0 = W0 j
  wc : ∀ j, ContinuousOn (W j) (Ico 0 S)
  wd : ∀ j, ∀ t ∈ Ioo 0 S, HasDerivAt (W j) (OmD m (c t) (deriv c t) (W j t)) t
  wΦ : ∀ j, ∀ t ∈ Ico T S, W j t = Φ j (c t)

theorem fl_curve {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (H : IsFl 1 m Φ U) {c : ℝ → CV n} {t : ℝ} (hz : c t ∈ U) (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun t => Φ (c t)) (OmD m (c t) (deriv c t) (Φ (c t))) t := by
  rw [hasDerivAt_pi]; intro k
  have := H.along hz hc.hasDerivAt k
  rwa [one_mul] at this

theorem St.step {ι : Type} {m : ℕ} (hm : Odd m) {c : ℝ → CV n} (hcont : ContinuousOn c (Icc 0 1)) (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t)
    {W0 : ι → CV n} {P : ι → ι → ℂ} {T S : ℝ} {U : Set (CV n)} {Φ L : ι → CV n → CV n} {W : ι → ℝ → CV n} (H : St m c W0 P T S U Φ L W)
    {T' S' : ℝ} {U' : Set (CV n)} (hT' : T' ∈ Ioo T S) (hS' : T' < S') (hS1 : S' ≤ 1) (hU' : IsOpen U') (hc' : Convex ℝ U') (hr' : U' ⊆ RegS n) (hin : ∀ t ∈ Ico T' S', c t ∈ U') :
    ∃ Φ' L' W', St m c W0 P T' S' U' Φ' L' W' := by
  classical
  have hTU : c T' ∈ U := H.inU T' ⟨hT'.1.le, hT'.2⟩
  have hTU' : c T' ∈ U' := hin T' ⟨le_refl _, hS'⟩
  choose Φ' h1 h2 using fun j => fl_exists 1 m hU' hc' hr' hTU' (Φ j (c T'))
  choose L' h3 h4 using fun j => fl_exists (-1) m hU' hc' hr' hTU' (L j (c T'))
  have hVo := H.op.inter hU'
  have hVc := H.cv.inter hc'
  have hVr : U ∩ U' ⊆ RegS n := inter_subset_left.trans H.rg
  have eΦ : ∀ j, ∀ z ∈ U ∩ U', Φ' j z = Φ j z := fun j z hz => fl_unique hVo hVc hVr ((h2 j).mono inter_subset_right) ((H.fl j).mono inter_subset_left) ⟨hTU, hTU'⟩ (h1 j) hz
  have eL : ∀ j, ∀ z ∈ U ∩ U', L' j z = L j z := fun j z hz => fl_unique hVo hVc hVr ((h4 j).mono inter_subset_right) ((H.dl j).mono inter_subset_left) ⟨hTU, hTU'⟩ (h3 j) hz
  have hT0 : 0 < T' := H.T0.trans_lt hT'.1
  have hne : ∀ j, ∀ z ∈ U', L' j z ≠ 0 := fun j z hz => fl_ne hU' hc' hr' (h4 j) hTU' (by rw [h3]; exact H.ne j _ hTU) hz
  obtain ⟨y, hyV, hy0⟩ : ∃ y ∈ U ∩ U', ∀ k, y k ≠ 0 := by
    have hγ : Continuous fun s : ℝ => fun k => c T' k + (s : ℂ) := by fun_prop
    have h5 : ∀ᶠ s : ℝ in 𝓝[>] 0, (fun k => c T' k + (s : ℂ)) ∈ U ∩ U' :=
      (hγ.continuousAt.eventually_mem (hVo.mem_nhds (by simpa using (⟨hTU, hTU'⟩ : c T' ∈ U ∩ U')))).filter_mono nhdsWithin_le_nhds
    have h6 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, c T' k + (s : ℂ) ≠ 0 := eventually_all.2 fun k => by
      filter_upwards [ne_right (-(c T' k).re)] with s hs h7
      apply hs; have := congrArg Complex.re h7; simp at this; linarith
    obtain ⟨s, h7, h8⟩ := (h5.and h6).exists
    exact ⟨_, h7, h8⟩
  let W' : ι → ℝ → CV n := fun j t => if t < T' then W j t else Φ' j (c t)
  obtain ⟨ε, hε, hnear⟩ : ∃ ε > 0, ∀ j, ∀ t ∈ Ioo (T' - ε) T', W j t = Φ' j (c t) := by
    have h5 : ∀ᶠ t in 𝓝 T', c t ∈ U ∩ U' := (hdiff T' ⟨hT0, hS'.trans_le hS1⟩).continuousAt.eventually_mem (hVo.mem_nhds ⟨hTU, hTU'⟩)
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    refine ⟨min ε (T' - T), lt_min hε (sub_pos.2 hT'.1), fun j t ht => ?_⟩
    have h7 : T' - ε < t := by have := min_le_left ε (T' - T); linarith [ht.1]
    have h8 : T < t := by have := min_le_right ε (T' - T); linarith [ht.1]
    rw [H.wΦ j t ⟨h8.le, ht.2.trans hT'.2⟩, eΦ j]
    exact h6 t (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  have hd1 : ∀ j, ∀ t ∈ Ioo 0 S', HasDerivAt (W' j) (OmD m (c t) (deriv c t) (W' j t)) t := by
    intro j t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hS1⟩
    by_cases h5 : t < T'
    · have h6 : W' j t = W j t := by simp only [W', if_pos h5]
      rw [h6]
      refine (H.wd j t ⟨ht.1, h5.trans hT'.2⟩).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h5] with s hs; simp only [W', if_pos hs]
    · have h6 : W' j t = Φ' j (c t) := by simp only [W', if_neg h5]
      rw [h6]
      refine (fl_curve (h2 j) (hin t ⟨not_lt.1 h5, ht.2⟩) (hdiff t ht1)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by linarith [not_lt.1 h5] : T' - ε < t)] with s hs
      by_cases h7 : s < T'
      · simp only [W', if_pos h7]; exact hnear j s ⟨hs, h7⟩
      · simp only [W', if_neg h7]
  refine ⟨Φ', L', W', ⟨hT0.le, hS', hS1, hU', hc', hr', hin, h2, h4, hne, fun j => ?_, fun i j z hz => ?_, fun j => ?_, fun j t ht => ?_, hd1, fun j t ht => ?_⟩⟩
  · refine HV_convex hm hU' hc' hr' (h4 j) (hne j) hyV.2 hy0 ?_
    rw [eL j y hyV]; exact H.hv j y hyV.1 hy0
  · rw [pair_const hc' (h4 i) (h2 j) hTU' hz, h1, h3]; exact H.bpc i j _ hTU
  · simp only [W', if_pos hT0]; exact H.w0 j
  · rcases ht.1.eq_or_lt with h5 | h5
    · subst h5
      have h6 := H.wc j 0 ⟨le_refl _, hT0.trans hT'.2⟩
      have h7 : W' j =ᶠ[𝓝 0] W j := by filter_upwards [gt_mem_nhds hT0] with s hs; simp only [W', if_pos hs]
      have h8 : ContinuousWithinAt (W j) (Ico 0 S') 0 := by
        refine h6.mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Iio S, isOpen_Iio, hT0.trans hT'.2, fun s hs => ⟨hs.2.1, hs.1⟩⟩
      exact h8.congr_of_eventuallyEq (h7.filter_mono nhdsWithin_le_nhds) h7.self_of_nhds
    · exact (hd1 j t ⟨h5, ht.2⟩).continuousAt.continuousWithinAt
  · simp only [W', if_neg (not_lt.2 ht.1)]

/-- **The continuation reaches the last stretch of the path.** -/
theorem St.reach {ι : Type} {m : ℕ} (hm : Odd m) {c : ℝ → CV n} (hcont : ContinuousOn c (Icc 0 1)) (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t)
    (hreg : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ RegS n) {W0 : ι → CV n} {P : ι → ι → ℂ} {S : ℝ} {U : Set (CV n)} {Φ L : ι → CV n → CV n} {W : ι → ℝ → CV n} (H : St m c W0 P 0 S U Φ L W)
    {τ : ℝ} (hτ : τ < 1) {V : Set (CV n)} (hV : IsOpen V) (hVc : Convex ℝ V) (hVr : V ⊆ RegS n) (hVin : ∀ t ∈ Ico τ 1, c t ∈ V) :
    ∃ T Φ' L' W', τ ≤ T ∧ St m c W0 P T 1 V Φ' L' W' := by
  let A : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ ∃ T S U Φ L W, t ∈ Ico T S ∧ St m c W0 P T S U Φ L W}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_refl _, zero_lt_one⟩, 0, S, U, Φ, L, W, ⟨le_refl _, H.TS⟩, H⟩
  have hAll : ∀ t ∈ Ico (0 : ℝ) 1, t ∈ A := by
    intro t ht
    by_contra hcon
    let B : Set ℝ := A ∩ Iic t
    have hB0 : (0 : ℝ) ∈ B := ⟨hA0, ht.1⟩
    have hBb : BddAbove B := ⟨t, fun s hs => hs.2⟩
    set s := sSup B with hs
    have hs0 : 0 ≤ s := le_csSup hBb hB0
    have hst : s ≤ t := csSup_le ⟨0, hB0⟩ fun x hx => hx.2
    have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs0, hst.trans_lt ht.2⟩
    have hsA : s ∈ A := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h]; exact hA0
      · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 isOpen_RegS (c s) (hreg s hs1)
        have h2 := (hdiff s ⟨h, hs1.2⟩).continuousAt.eventually_mem (ball_mem_nhds (c s) hr)
        obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
        obtain ⟨x, hx, hx1⟩ := exists_lt_of_lt_csSup ⟨0, hB0⟩ (show max (s - ε) 0 < s from max_lt (by linarith) h)
        have hxs : x ≤ s := le_csSup hBb hx
        rcases hxs.eq_or_lt with h4 | h4
        · rw [← h4]; exact hx.1
        obtain ⟨T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩ := hx.1.2
        have hx2 : s - ε < x := (le_max_left _ _).trans_lt hx1
        obtain ⟨T', h7, h8⟩ := exists_between (lt_min h5.2 h4)
        obtain ⟨Φ₃, L₃, W₃, h9⟩ := h6.step hm hcont hdiff (T' := T') (S' := min (s + ε) 1) (U' := ball (c s) r) ⟨h5.1.trans_lt h7, h8.trans_le (min_le_left _ _)⟩
          (lt_min (by linarith [h8.trans_le (min_le_right S₂ s)]) ((h8.trans_le (min_le_right _ _)).trans hs1.2)) (min_le_right _ _) isOpen_ball (convex_ball _ _) h1
          (fun q hq => h3 q (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> [linarith [hq.1]; linarith [hq.2.trans_le (min_le_left (s + ε) 1)]]))
        exact ⟨hs1, _, _, _, _, _, _, ⟨(h8.trans_le (min_le_right _ _)).le, lt_min (by linarith) hs1.2⟩, h9⟩
    obtain ⟨_, T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩ := hsA
    have hst' : s < t := lt_of_le_of_ne hst fun h => hcon (h ▸ ⟨hs1, T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩)
    obtain ⟨q, h7, h8⟩ := exists_between (lt_min h5.2 hst')
    have hq : q ∈ B := ⟨⟨⟨hs0.trans h7.le, (h8.trans_le (min_le_right _ _)).trans ht.2⟩, T, S₂, U₂, Φ₂, L₂, W₂, ⟨h5.1.trans h7.le, h8.trans_le (min_le_left _ _)⟩, h6⟩, (h8.trans_le (min_le_right _ _)).le⟩
    exact absurd (le_csSup hBb hq) (not_le.2 h7)
  obtain ⟨_, T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩ := hAll (max τ 0) ⟨le_max_right _ _, max_lt hτ zero_lt_one⟩
  obtain ⟨T', h7, h8⟩ := exists_between h5.2
  obtain ⟨Φ₃, L₃, W₃, h9⟩ := h6.step hm hcont hdiff (T' := T') (S' := 1) (U' := V) ⟨h5.1.trans_lt h7, h8⟩ (h8.trans_le h6.S1) le_rfl hV hVc hVr
    (fun q hq => hVin q ⟨((le_max_left _ _).trans h7.le).trans hq.1, hq.2⟩)
  exact ⟨T', Φ₃, L₃, W₃, (le_max_left _ _).trans h7.le, h9⟩

/-- A convex open set of regular points around the last stretch of a straight ray. -/
theorem ray_convex {x v : CV n} {δ : ℝ} (hδ : 0 < δ) (h : ∀ s ∈ Ioc 0 δ, x + (s : ℂ) • v ∈ RegS n) :
    ∃ V : Set (CV n), IsOpen V ∧ Convex ℝ V ∧ V ⊆ RegS n ∧ ∃ ε > 0, ε ≤ δ ∧ ∀ s ∈ Ioc 0 ε, x + (s : ℂ) • v ∈ V := by
  classical
  have one : ∀ g : CV n →L[ℂ] ℂ, (∀ s ∈ Ioc 0 δ, g (x + (s : ℂ) • v) ≠ 0) → ∃ a : ℂ, ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioc 0 ε, 0 < (a * g (x + (s : ℂ) • v)).re := by
    intro g hg
    have hgs : ∀ s : ℝ, g (x + (s : ℂ) • v) = g x + s * g v := fun s => by simp
    by_cases h0 : g x = 0
    · have hv0 : g v ≠ 0 := fun h1 => hg δ ⟨hδ, le_refl _⟩ (by rw [hgs, h0, h1]; ring)
      refine ⟨(g v)⁻¹, 1, one_pos, fun s hs => ?_⟩
      rw [hgs, h0, zero_add, mul_comm (s : ℂ), ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]; simpa using hs.1
    · have hc : ContinuousAt (fun s : ℝ => ((g x)⁻¹ * g (x + (s : ℂ) • v)).re) 0 := by
        simp only [hgs]; fun_prop
      have h1 : ∀ᶠ s : ℝ in 𝓝 0, 0 < ((g x)⁻¹ * g (x + (s : ℂ) • v)).re := hc.eventually (lt_mem_nhds (by simp [hgs, inv_mul_cancel₀ h0]))
      obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
      exact ⟨(g x)⁻¹, ε / 2, by positivity, fun s hs => h2 s (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])⟩
  choose! a e h1 h2 using fun i : Rx n => one (ra i) (fun s hs => ra_ne (h s hs) i)
  obtain ⟨ε, hε, h3⟩ := small_ex h1
  refine ⟨{z | ∀ i, 0 < (a i * ra i z).re}, ?_, ?_, ?_, min ε δ, lt_min hε hδ, min_le_right _ _, fun s hs i => h2 i s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (h3 i))⟩⟩
  · rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  · intro z hz w hw p q hp hq hpq i
    have : (a i * ra i (p • z + q • w)).re = p * (a i * ra i z).re + q * (a i * ra i w).re := by
      have e : ra i (p • z + q • w) = (p : ℂ) * ra i z + (q : ℂ) * ra i w := by
        rw [map_add, show p • z = (p : ℂ) • z by funext k; simp, show q • w = (q : ℂ) • w by funext k; simp, map_smul, map_smul]; rfl
      rw [e, mul_add, Complex.add_re, mul_left_comm, mul_left_comm (a i), Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [this]
    rcases hp.eq_or_lt with h4 | h4
    · subst h4
      have : q = 1 := by linarith
      subst this; simpa using hw i
    · have := mul_pos h4 (hz i); have := mul_nonneg hq (hw i).le; linarith
  · intro z hz j k hjk
    have h4 := hz (⟨(k, j), Ne.symm hjk⟩, 1, -1)
    have h5 := hz (⟨(k, j), Ne.symm hjk⟩, 1, 1)
    rw [ra_apply] at h4 h5
    constructor
    · intro h6
      rw [show (((1 : ℤˣ) : ℤ) : ℂ) * z k + (((-1 : ℤˣ) : ℤ) : ℂ) * z j = 0 by push_cast; linear_combination h6] at h4
      simp at h4
    · intro h6
      rw [show (((1 : ℤˣ) : ℤ) : ℂ) * z k + (((1 : ℤˣ) : ℤ) : ℂ) * z j = 0 by push_cast; linear_combination h6] at h5
      simp at h5

end DNPOS
