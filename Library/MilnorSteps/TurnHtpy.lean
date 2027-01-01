/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.IsRootOf

@[expose] public section

/-!
# The turn round a mirror is homotopic to the half turn

HAND PROOF. (1) `root_one`: a continuous function on `[0, 1]` with values in the `n`-th roots of unity and the value 1 at 0 is 1. (2) The half turn `hf` from `y` to `s_j y` multiplies the coordinate `α_j` by `e^(iπt)` and keeps the component in the mirror `H_j`. (3) `turn_htpy`: let `Y₀` be a point of `H_j` on no other mirror, let `u` be analytic with `u(Y₀) = 1`, and let `y(t)` be a path near `Y₀` from `y(0)` to `s_j y(0)`, off `H_j`, with `a (α_j u)^(m+1) = d e^(i f(t))`, where `f` goes from 0 to `(m+1)π`. By (1) `α_j u (y(t)) = α_j u (y(0)) e^(i f(t)/(m+1))`. With the logarithm of `u` near 1 this is
`α_j(y(t)) = α_j(y(0)) e^(Λ(t))` with a continuous `Λ`, `Λ(0) = 0`. At the end `α_j(y(1)) = -α_j(y(0))`, and `log u` is small, so `Λ(1) = iπ` exactly. The straight homotopy from `Λ(t)` to `iπt`, together with the straight homotopy of the component in `H_j` to the constant component, joins `y` to the half turn with fixed ends. The coordinate `α_j` is never 0 on it, and all points stay in a ball round `Y₀` that meets only mirrors through `Y₀`. So the homotopy avoids all mirrors.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR)

open CLHREAL (wC)

open Z3Flat

open Set (Icc)

/-- a continuous function `h` on `[0, 1]` with `h^n = 1` and `h(0) = 1` is `1` -/
theorem root_one {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ} (hc : ContinuousOn h (Icc 0 1)) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, h t ^ n = 1) (h0 : h 0 = 1) : ∀ t ∈ Icc (0 : ℝ) 1, h t = 1 := by
  have hfin : ({z : ℂ | z ^ n = 1}).Finite := by
    refine ((Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet).subset fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact hz
  haveI : DiscreteTopology {z : ℂ | z ^ n = 1} := hfin.instDiscreteTopology
  obtain ⟨y, hy, hc⟩ := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).eqOn_const_of_mapsTo (f := h) (T := {z : ℂ | z ^ n = 1}) ⟨inferInstance⟩ hc h1 ⟨1, one_pow n⟩
  have e : h 0 = y := hc (Set.left_mem_Icc.2 zero_le_one)
  exact fun t ht => (hc ht).trans (e.symm.trans h0)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **the half turn of `lem:wall`** from `y` to `s_j y`: `α_j` turns counterclockwise by `π`, the component in the mirror is constant -/
noncomputable def hf (M : CoxeterMatrix B) (j : B) (y : B → ℂ) (t : ℝ) : B → ℂ := y + ((Complex.exp (Real.pi * t * Complex.I) - 1) * pr M (simpleRoot j) y) • cv (simpleRoot j)

theorem pr_jj (hM : F16.IsIrreducible M) (cs : CoxeterSystem M W) (j : B) : pr M (simpleRoot j) (cv (simpleRoot j)) = 1 := by
  have h1 := HREALM.wC_simple (cs := cs) j (cv (simpleRoot j))
  have h2 := CLHREAL.pr_wC (cs := cs) (cs.simple j) (simpleRoot j) (cv (simpleRoot j))
  have h3 : pr M (simpleRoot j) (cv (simpleRoot j)) ≠ 0 := by
    rw [CLHREAL.pr_cv]; have := F16.Glue.geometricForm_pos cs (simpleRoot j) (fun h => by have := DFunLike.congr_fun h j; simp [simpleRoot] at this)
    exact_mod_cast (by first | exact this.ne' | simpa using this.ne')
  rw [cs.inv_simple, F16.Glue.geometricRepresentation_simple_apply] at h2
  rw [h1, map_sub, map_smul, smul_eq_mul] at h2
  first
    | (have h4 : pr M (simpleRoot j) (cv (simpleRoot j)) = ((CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) : ℝ) : ℂ) := CLHREAL.pr_cv _ _
       rw [h4, F16.Glue.geometricForm_simpleRoot_simpleRoot]; simp)
    | simp_all

theorem hf_one (j : B) (y : B → ℂ) : hf M j y 1 = wC cs (cs.simple j) y := by
  unfold hf; rw [HREALM.wC_simple]
  have : Complex.exp (Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by rw [Complex.ofReal_one, mul_one]; exact Complex.exp_pi_mul_I
  rw [this, sub_eq_add_neg y, ← neg_smul]; congr 2; ring

theorem hf_zero (j : B) (y : B → ℂ) : hf M j y 0 = y := by unfold hf; simp

/-- a root that vanishes on `H_j` is a multiple of `α_j` -/
theorem root_j {j : B} {b : B →₀ ℝ} (hb : b ∈ roots cs) (h : ∀ i ∈ Finset.univ.erase j, b i = 0) : b j ≠ 0 ∧ ∀ y : B → ℂ, pr M b y = b j * pr M (simpleRoot j) y := by
  have e : b = b j • simpleRoot j := by
    ext i; by_cases hi : i = j
    · subst hi; simp [simpleRoot]
    · rw [h i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]; simp [simpleRoot, Finsupp.single_apply, Ne.symm hi]
  refine ⟨fun h0 => F16.Glue.root_ne_zero cs hb (by rw [e, h0, zero_smul]), fun y => ?_⟩
  conv_lhs => rw [e]
  rw [pr_apply, pr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; push_cast; ring

/-- **the winding number is that of the half turn, and the homotopy near the point of `H_j`** -/
theorem turn_htpy (hM : F16.IsIrreducible M) (cs : CoxeterSystem M W) {m : ℕ} {j : B} {Y0 : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b Y0 = 0 ↔ ∀ i ∈ Finset.univ.erase j, b i = 0) {u : (B → ℂ) → ℂ} (hu : AnalyticAt ℂ u Y0) (hu1 : u Y0 = 1) :
    ∃ N ∈ 𝓝 Y0, ∀ y : ℝ → B → ℂ, ContinuousOn y (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, y t ∈ N) → (∀ t ∈ Icc (0 : ℝ) 1, pr M (simpleRoot j) (y t) ≠ 0) → y 1 = wC cs (cs.simple j) (y 0) →
      ∀ (a d : ℂ) (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = (m + 1) * Real.pi → d ≠ 0 → (∀ t ∈ Icc (0 : ℝ) 1, a * (pr M (simpleRoot j) (y t) * u (y t)) ^ (m + 1) = d * Complex.exp (f t * Complex.I)) →
        ∃ H : ℝ × ℝ → B → ℂ, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = y t ∧ H (1, t) = hf M j (y 0) t) ∧ (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = y 0 ∧ H (s, 1) = wC cs (cs.simple j) (y 0)) ∧
          ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ b ∈ roots cs, pr M b (H q) ≠ 0 := by
  set α := pr M (simpleRoot j) with hα
  set v : B → ℂ := cv (simpleRoot j) with hv
  have hav : α v = 1 := pr_jj hM cs j
  have hαc : Continuous α := α.continuous
  have hsj : simpleRoot j ∈ roots cs := F16.Glue.simpleRoot_mem_roots cs j
  have hY : α Y0 = 0 := (hz _ ((mem_RR cs).2 hsj)).2 fun i hi => by simp [simpleRoot, Finsupp.single_apply, (Finset.mem_erase.1 hi).1.symm]
  let π0 : (B → ℂ) → B → ℂ := fun y => y - α y • v
  have hπc : Continuous π0 := continuous_id.sub (hαc.smul continuous_const)
  have hπ0 : π0 Y0 = Y0 := by show Y0 - α Y0 • v = Y0; rw [hY, zero_smul, sub_zero]
  have hαπ : ∀ y, α (π0 y) = 0 := fun y => by show α (y - α y • v) = 0; rw [map_sub, map_smul, hav, smul_eq_mul, mul_one, sub_self]
  have hs0 : ∀ y, wC cs (cs.simple j) y = y - (2 * α y) • v := fun y => HREALM.wC_simple cs j y
  obtain ⟨r, hr, hsm⟩ := small_ex cs Y0
  have hlog : ContinuousAt (fun y => Complex.log (u y)) Y0 := hu.continuousAt.clog (by rw [hu1]; exact Complex.one_mem_slitPlane)
  have n1 : ∀ᶠ y in 𝓝 Y0, AnalyticAt ℂ u y ∧ u y ∈ Complex.slitPlane := hu.eventually_analyticAt.and (hu.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [hu1]; exact Complex.one_mem_slitPlane)))
  have n2 : ∀ᶠ y in 𝓝 Y0, ‖Complex.log (u y)‖ < 1 := by
    exact Filter.Tendsto.eventually_lt_const (by rw [hu1, Complex.log_one, norm_zero]; exact one_pos) hlog.norm.tendsto
  have n3 : ∀ᶠ y in 𝓝 Y0, ‖π0 y - Y0‖ < r / 2 := by
    exact Filter.Tendsto.eventually_lt_const (by show ‖π0 Y0 - Y0‖ < r / 2; rw [hπ0, sub_self, norm_zero]; positivity) ((hπc.sub continuous_const).norm.tendsto Y0)
  have n4 : ∀ᶠ y in 𝓝 Y0, ‖α y‖ * Real.exp 2 * ‖v‖ < r / 2 := by
    exact Filter.Tendsto.eventually_lt_const (by show ‖α Y0‖ * Real.exp 2 * ‖v‖ < r / 2; rw [hY, norm_zero, zero_mul, zero_mul]; positivity) (((hαc.norm.mul continuous_const).mul continuous_const : Continuous fun y => ‖α y‖ * Real.exp 2 * ‖v‖).tendsto Y0)
  refine ⟨_, (n1.and (n2.and (n3.and n4))), fun y hyc hyN hy0 hy1 a d f hfc f0 f1 hd hval => ?_⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hyN : ∀ t ∈ Icc (0 : ℝ) 1, (AnalyticAt ℂ u (y t) ∧ u (y t) ∈ Complex.slitPlane) ∧ ‖Complex.log (u (y t))‖ < 1 ∧ ‖π0 (y t) - Y0‖ < r / 2 ∧ ‖α (y t)‖ * Real.exp 2 * ‖v‖ < r / 2 := hyN
  have hu0 : ∀ t ∈ Icc (0 : ℝ) 1, u (y t) ≠ 0 := fun t ht => Complex.slitPlane_ne_zero (hyN t ht).1.2
  have huc : ContinuousOn (fun t => u (y t)) (Icc 0 1) := fun t ht => (hyN t ht).1.1.continuousAt.comp_continuousWithinAt (hyc t ht)
  have hαy : ContinuousOn (fun t => α (y t)) (Icc 0 1) := hαc.comp_continuousOn hyc
  have hlc : ContinuousOn (fun t => Complex.log (u (y t))) (Icc 0 1) := fun t ht => (huc t ht).clog (hyN t ht).1.2
  have hm0 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have ha0 : a ≠ 0 := fun h => by have := hval 0 m0; rw [h, zero_mul] at this; exact mul_ne_zero hd (Complex.exp_ne_zero _) this.symm
  let E : ℝ → ℂ := fun t => Complex.exp (((f t / (m + 1) : ℝ) : ℂ) * Complex.I)
  have hEc : ContinuousOn E (Icc 0 1) := Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn (hfc.div_const _)).mul continuousOn_const)
  have hEp : ∀ t, E t ^ (m + 1) = Complex.exp (f t * Complex.I) := fun t => by
    show Complex.exp _ ^ (m + 1) = _
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have q0 : α (y 0) * u (y 0) ≠ 0 := mul_ne_zero (hy0 0 m0) (hu0 0 m0)
  have hrt := root_one (n := m + 1) (by omega) (h := fun t => α (y t) * u (y t) / (α (y 0) * u (y 0) * E t)) ((hαy.mul huc).div (continuousOn_const.mul hEc) fun t _ => mul_ne_zero q0 (Complex.exp_ne_zero _)) (fun t ht => by
    have h1 := hval t ht
    have h2 := hval 0 m0
    rw [f0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h2
    rw [div_pow, mul_pow _ (E t), hEp, div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ q0) (Complex.exp_ne_zero _))]
    refine mul_left_cancel₀ ha0 ?_
    rw [h1, ← mul_assoc, h2]) (by
    show α (y 0) * u (y 0) / (α (y 0) * u (y 0) * E 0) = 1
    have : E 0 = 1 := by show Complex.exp _ = 1; rw [f0]; simp
    rw [this, mul_one, div_self q0])
  have hαu : ∀ t ∈ Icc (0 : ℝ) 1, α (y t) * u (y t) = α (y 0) * u (y 0) * E t := fun t ht => (div_eq_one_iff_eq (mul_ne_zero q0 (Complex.exp_ne_zero _))).1 (hrt t ht)
  let Λ : ℝ → ℂ := fun t => Complex.log (u (y 0)) - Complex.log (u (y t)) + ((f t / (m + 1) : ℝ) : ℂ) * Complex.I
  have hΛc : ContinuousOn Λ (Icc 0 1) := (continuousOn_const.sub hlc).add ((Complex.continuous_ofReal.comp_continuousOn (hfc.div_const _)).mul continuousOn_const)
  have hΛ : ∀ t ∈ Icc (0 : ℝ) 1, α (y t) = α (y 0) * Complex.exp (Λ t) := fun t ht => by
    show _ = _ * Complex.exp (Complex.log (u (y 0)) - Complex.log (u (y t)) + _)
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hu0 0 m0), Complex.exp_log (hu0 t ht)]
    have := hαu t ht
    have hut := hu0 t ht
    field_simp
    rw [this]; try ring
  have hΛ0 : Λ 0 = 0 := by show _ - _ + _ = _; rw [f0]; simp
  have hΛ1 : Λ 1 = Real.pi * Complex.I := by
    have e1 : Λ 1 = (Complex.log (u (y 0)) - Complex.log (u (y 1))) + Real.pi * Complex.I := by
      show _ - _ + _ = _; rw [f1]; congr 2
      rw [show ((m : ℝ) + 1) * Real.pi / (m + 1) = Real.pi by field_simp]
    have e2 := hΛ 1 m1
    have e3 : α (y 1) = -α (y 0) := by rw [hy1, hs0, map_sub, map_smul, hav, smul_eq_mul]; ring
    rw [e3, e1, Complex.exp_add, Complex.exp_pi_mul_I] at e2
    have e4 : Complex.exp (Complex.log (u (y 0)) - Complex.log (u (y 1))) = 1 := mul_left_cancel₀ (hy0 0 m0) (by linear_combination e2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e4
    have e5 : ‖Complex.log (u (y 0)) - Complex.log (u (y 1))‖ < 2 := (norm_sub_le _ _).trans_lt (by linarith [(hyN 0 m0).2.1, (hyN 1 m1).2.1])
    have e6 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hn] at e5
      have h2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
        simp [abs_of_pos Real.pi_pos]
      rw [h2] at e5
      nlinarith [Real.pi_gt_three]
    rw [e1, hn, e6]; simp
  let H : ℝ × ℝ → B → ℂ := fun q => ((1 - q.1 : ℝ) : ℂ) • π0 (y q.2) + ((q.1 : ℝ) : ℂ) • π0 (y 0) + (α (y 0) * Complex.exp (((1 - q.1 : ℝ) : ℂ) * Λ q.2 + ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I))) • v
  have hsnd : Set.MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun q hq => hq.2
  have hyd : ∀ t, π0 (y t) + α (y t) • v = y t := fun t => sub_add_cancel _ _
  have hαH : ∀ q, α (H q) = α (y 0) * Complex.exp (((1 - q.1 : ℝ) : ℂ) * Λ q.2 + ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I)) := fun q => by
    show α (_ + _ + _) = _
    rw [map_add, map_add, map_smul, map_smul, map_smul, hαπ, hαπ, hav]; simp
  have hball : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H q ∈ Metric.ball Y0 r := fun q hq => by
    rw [mem_ball_iff_norm]
    have hq1 := hq.1
    have hq2 := hq.2
    have e : H q - Y0 = (((1 - q.1 : ℝ) : ℂ) • (π0 (y q.2) - Y0) + ((q.1 : ℝ) : ℂ) • (π0 (y 0) - Y0)) + (α (y 0) * Complex.exp (((1 - q.1 : ℝ) : ℂ) * Λ q.2 + ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I))) • v := by
      funext i
      show ((((1 - q.1 : ℝ) : ℂ) * π0 (y q.2) i + ((q.1 : ℝ) : ℂ) * π0 (y 0) i) + _ * v i) - Y0 i = (((1 - q.1 : ℝ) : ℂ) * (π0 (y q.2) i - Y0 i) + ((q.1 : ℝ) : ℂ) * (π0 (y 0) i - Y0 i)) + _ * v i
      push_cast; ring
    rw [e]
    have b1 : ‖((1 - q.1 : ℝ) : ℂ) • (π0 (y q.2) - Y0) + ((q.1 : ℝ) : ℂ) • (π0 (y 0) - Y0)‖ ≤ r / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [hq1.2]), Real.norm_of_nonneg hq1.1]
      have c1 := (hyN _ hq2).2.2.1.le
      have c2 := (hyN 0 m0).2.2.1.le
      have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 1 - q.1 by linarith [hq1.2])
      have := mul_le_mul_of_nonneg_left c2 hq1.1
      linarith
    have b2 : ‖(α (y 0) * Complex.exp (((1 - q.1 : ℝ) : ℂ) * Λ q.2 + ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I))) • v‖ < r / 2 := by
      refine lt_of_le_of_lt ?_ (hyN 0 m0).2.2.2
      rw [norm_smul, norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)) (norm_nonneg _)
      have d1 : (Λ q.2).re ≤ 2 := by
        have : (Λ q.2).re = (Complex.log (u (y 0)) - Complex.log (u (y q.2))).re := by show (_ + _ : ℂ).re = _; rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
        rw [this]
        refine ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)) |> (le_abs_self _).trans
        linarith [(hyN 0 m0).2.1, (hyN _ hq2).2.1]
      have d2 : (((1 - q.1 : ℝ) : ℂ) * Λ q.2 + ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I)).re = (1 - q.1) * (Λ q.2).re := by
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; simp
      rw [d2]
      nlinarith [hq1.1, hq1.2]
    linarith [norm_add_le (((1 - q.1 : ℝ) : ℂ) • (π0 (y q.2) - Y0) + ((q.1 : ℝ) : ℂ) • (π0 (y 0) - Y0)) ((α (y 0) * Complex.exp (((1 - q.1 : ℝ) : ℂ) * Λ q.2 + ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I))) • v)]
  refine ⟨H, ?_, fun t ht => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, fun q hq b hb => ?_⟩
  · have c1 : ContinuousOn (fun q : ℝ × ℝ => π0 (y q.2)) (Icc 0 1 ×ˢ Icc 0 1) := hπc.comp_continuousOn (hyc.comp continuousOn_snd hsnd)
    have c2 : ContinuousOn (fun q : ℝ × ℝ => Λ q.2) (Icc 0 1 ×ˢ Icc 0 1) := hΛc.comp continuousOn_snd hsnd
    have c3 : Continuous fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ) := by fun_prop
    have c4 : Continuous fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) := by fun_prop
    have c5 : Continuous fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) * (Real.pi * q.2 * Complex.I) := by fun_prop
    exact ((c3.continuousOn.smul c1).add (c4.smul continuous_const).continuousOn).add ((continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn ((c3.continuousOn.mul c2).add c5.continuousOn))).smul continuousOn_const)
  · show ((1 - (0 : ℝ) : ℝ) : ℂ) • π0 (y t) + (((0 : ℝ)) : ℂ) • π0 (y 0) + (α (y 0) * Complex.exp (((1 - (0 : ℝ) : ℝ) : ℂ) * Λ t + (((0 : ℝ)) : ℂ) * (Real.pi * t * Complex.I))) • v = y t
    rw [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, add_zero, ← hΛ t ht, hyd]
  · show ((1 - (1 : ℝ) : ℝ) : ℂ) • π0 (y t) + (((1 : ℝ)) : ℂ) • π0 (y 0) + (α (y 0) * Complex.exp (((1 - (1 : ℝ) : ℝ) : ℂ) * Λ t + (((1 : ℝ)) : ℂ) * (Real.pi * t * Complex.I))) • v = y 0 + ((Complex.exp (Real.pi * t * Complex.I) - 1) * α (y 0)) • v
    rw [sub_self, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, zero_add, zero_mul, zero_add, one_mul]
    conv_rhs => rw [← hyd 0]
    rw [show α (π0 (y 0) + α (y 0) • v) = α (y 0) by rw [hyd], add_assoc, ← add_smul]; congr 2; ring
  · show ((1 - s : ℝ) : ℂ) • π0 (y 0) + ((s : ℝ) : ℂ) • π0 (y 0) + (α (y 0) * Complex.exp (((1 - s : ℝ) : ℂ) * Λ 0 + ((s : ℝ) : ℂ) * (Real.pi * ((0 : ℝ) : ℂ) * Complex.I))) • v = y 0
    have ee : Complex.exp (((1 - s : ℝ) : ℂ) * 0 + ((s : ℝ) : ℂ) * (Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = 1 := by simp
    rw [hΛ0, ← add_smul, ee, mul_one]
    rw [show ((1 - s : ℝ) : ℂ) + ((s : ℝ) : ℂ) = 1 by push_cast; ring, one_smul, hyd]
  · show ((1 - s : ℝ) : ℂ) • π0 (y 1) + ((s : ℝ) : ℂ) • π0 (y 0) + (α (y 0) * Complex.exp (((1 - s : ℝ) : ℂ) * Λ 1 + ((s : ℝ) : ℂ) * (Real.pi * ((1 : ℝ) : ℂ) * Complex.I))) • v = _
    have e : π0 (y 1) = π0 (y 0) := by
      show y 1 - α (y 1) • v = y 0 - α (y 0) • v
      rw [hy1, hs0, map_sub, map_smul, hav, smul_eq_mul, mul_one, sub_sub, ← add_smul]; congr 2; ring
    rw [e, hΛ1, ← add_smul, show ((1 - s : ℝ) : ℂ) + ((s : ℝ) : ℂ) = 1 by push_cast; ring, one_smul,
      show ((1 - s : ℝ) : ℂ) * (Real.pi * Complex.I) + ((s : ℝ) : ℂ) * (Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I, hs0]
    conv_rhs => rw [← hyd 0]
    rw [show α (π0 (y 0) + α (y 0) • v) = α (y 0) by rw [hyd], add_sub_assoc, ← sub_smul]; congr 2; ring
  · by_cases hb0 : pr M b Y0 = 0
    · obtain ⟨c1, c2⟩ := root_j hb ((hz b ((mem_RR cs).2 hb)).1 hb0)
      rw [c2]
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 c1) ?_
      have := hαH q; rw [hα] at this; rw [this]
      exact mul_ne_zero (hy0 0 m0) (Complex.exp_ne_zero _)
    · exact hsm _ (hball q hq) b hb hb0

end A

end PLZ5
