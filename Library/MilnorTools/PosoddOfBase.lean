/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RayConvex
public import Library.MilnorTools.OmegaToC
public import Library.MilnorTools.SlopeBound
public import Library.MilnorTools.HasHeightOfHt
public import Library.MilnorTools.RealPeriodsOfPoint

@[expose] public section

/-!
# Type `D_n`: from one real point of the chamber to all points of the real locus

HAND PROOF. Let `m` be odd and `n ≥ 4`. The points of `V_ℂ` are vectors of `ℂⁿ` (`toC`, `cL`), and `bp` is the complex bilinear product. `UC` is the set of the `z` with real part in the open chamber. It is open and convex, and
no root is `0` on it, because each root is a nonnegative or a nonpositive combination of the simple roots (`UC_open`, `UC_convex`, `UC_reg`).
(1) `wall_eq`. Let `w` be a real flat vector field on the chamber and `Φ` a flat field on `UC` with `Φ = w` at one real point. Then `Φ = w` at each real point `x` of the chamber. Take a dual flat field `L` on `UC`. Along the segment
the derivative of `bp(L, w)` is `0`, because the connection is symmetric for `bp`; `bp(L, Φ)` is constant also (`pair_const`). So `bp(L(x), Φ(x)) = bp(L(x), w(x))`, and the value of `L` at `x` can be each unit vector (`fl_exists`).
(2) `dual_expand`. If `bp(ℓ_i, w_j) = p_j δ_ij` with all `p_j ≠ 0`, then `z = ∑_j (bp(z, w_j) / p_j) ℓ_j`: a left inverse of a square matrix is a right inverse.
(3) `point_of_base`. The hypothesis `BaseReal` gives wall flat fields `w_j`, one point `z₀` of the chamber with no coordinate `0`, and the dual basis `ℓ_j` of the `w_j(z₀)`, turned by the phase, with real periods at `z₀`. Let `X` be a
point of the real locus and `c` its path, straight near the end. Extend `w_j` and `ℓ_j` to flat fields and dual flat fields on `UC`. The real periods hold for the dual fields on the full convex set (`HV_convex`; here `m` is odd). The fields
continue along the path into a convex set of regular points around the last straight part `z(s) = x + s v` (`ray_convex`, `St.reach`). There the products `bp(z(s), Φ_j(z(s)))` go to `κ y_j / phase` with real `y_j`: this is the definition of
the real locus. So, by (2) and `drift`, the combination `Lr = ∑_j r_j L_j` with real `r_j` has the limit `e x` for `s → 0`. A real combination of functionals with real periods has real periods (`HV.sum`). If a coordinate of `z(s)` is `0` for
all `s`, there is only one such coordinate `k₀`, because the points are regular; replace it by a small number that is not `0`, at most `s²`, so that `Lr` changes by at most `s`. The limit theorem `end_hasHeight` for a ray with a functional
`e z + (a term that goes to 0)` then gives the real periods at `x`.
(4) `posodd_of_base`: put (3) into `posodd_of_point`.

FIDELITY. This is a support file. It states no printed result. `BaseReal` is a hypothesis of `point_of_base` and `posodd_of_base`; this file does not prove it.
-/

open FOLDU THMRED Metric Set Filter Topology

open scoped InnerProductSpace

namespace DNPOS

variable (n : ℕ) [hn : Fact (4 ≤ n)]

/-- the coordinates as a real linear equivalence -/
noncomputable def cL : (ED n × ED n) ≃L[ℝ] CV n := LinearEquiv.toContinuousLinearEquiv
  { toFun := toC n
    map_add' := fun x y => by funext k; apply Complex.ext <;> simp [toC]
    map_smul' := fun c x => by funext k; apply Complex.ext <;> simp [toC]
    invFun := fun z => (WithLp.toLp 2 fun k => (z k).re, WithLp.toLp 2 fun k => (z k).im)
    left_inv := fun x => by ext k <;> rfl
    right_inv := fun z => by funext k; rfl }

omit hn in
theorem cL_apply (z : ED n × ED n) : cL n z = toC n z := rfl

omit hn in
theorem cdot_toC (z w : ED n × ED n) : cdot z w = bp (toC n z) (toC n w) := by
  unfold cdot bp
  apply Complex.ext
  · simp [toC, PiLp.inner_apply, Finset.sum_sub_distrib, mul_comm]
  · simp [toC, PiLp.inner_apply, Finset.sum_add_distrib, mul_comm]

/-- The complexified chamber. -/
def UC : Set (CV n) := {z | ∀ i, 0 < ⟪dv n i, ((cL n).symm z).1⟫_ℝ}

theorem UC_open : IsOpen (UC n) := by
  unfold UC; rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)

theorem UC_convex : Convex ℝ (UC n) := by
  intro z hz w hw p q hp hq hpq i
  rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases hp.eq_or_lt with h4 | h4
  · subst h4
    have : q = 1 := by linarith
    subst this; simpa using hw i
  · have := mul_pos h4 (hz i); have := mul_nonneg hq (hw i).le; linarith

theorem UC_reg : UC n ⊆ RegS n := by
  intro z hz
  have h1 : toC n ((cL n).symm z) = z := (cL n).apply_symm_apply z
  rw [← h1]
  refine reg_toC n fun b hb h0 => ?_
  have H := realizes_D n
  have h2 : ⟪b, ((cL n).symm z).1⟫_ℝ = 0 := congrArg Complex.re h0
  rcases pos_or_neg H.root H.simple hb with h | h
  · exact (inner_pos_of_pos H.root h hz).ne' h2
  · have := inner_pos_of_pos H.root h hz
    rw [inner_neg_left, h2, neg_zero] at this; exact lt_irrefl _ this

omit hn in
theorem mem_UC {x : ED n} [Fact (4 ≤ n)] (hx : x ∈ chamber (dv n)) (y : ED n) : toC n (x, y) ∈ UC n := by
  intro i
  rw [← cL_apply, (cL n).symm_apply_apply]; exact hx i

/-- **A wall flat vector field is the restriction of a flat field.** -/
theorem wall_eq {m : ℕ} {j : Fin n} {w : ED n → ED n} (hw : IsWallFlat (Phi n) (dv n) m j w) {Φ : CV n → CV n} (hΦ : IsFl 1 m Φ (UC n))
    {x₀ x : ED n} (h0 : x₀ ∈ chamber (dv n)) (hx : x ∈ chamber (dv n)) (h : Φ (toC n (x₀, 0)) = toC n (w x₀, 0)) : Φ (toC n (x, 0)) = toC n (w x, 0) := by
  classical
  have key : ∀ L : CV n → CV n, IsFl (-1) m L (UC n) → bp (L (toC n (x, 0))) (toC n (w x, 0)) = bp (L (toC n (x₀, 0))) (toC n (w x₀, 0)) := by
    intro L hL
    let γ : ℝ → ED n := fun t => x₀ + t • (x - x₀)
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ chamber (dv n) := by
      intro t ht i
      simp only [γ]
      rw [inner_add_right, real_inner_smul_right, inner_sub_right]
      have h1 := h0 i; have h2 := hx i
      rcases ht.1.eq_or_lt with h3 | h3
      · rw [← h3]; simpa using h1
      · nlinarith [mul_pos h3 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
    have hγd : ∀ t, HasDerivAt γ (x - x₀) t := fun t => by
      have := ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
      simpa [γ] using this
    have hz : ∀ t, HasDerivAt (fun t => toC n (γ t, 0)) (toC n (x - x₀, 0)) t := fun t => by
      have h2 : HasDerivAt (fun t => ((γ t, 0) : ED n × ED n)) (x - x₀, 0) t := (hγd t).prodMk (hasDerivAt_const t 0)
      exact (cL n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h2
    have hWd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => toC n (w (γ t), 0)) (OmD m (toC n (γ t, 0)) (toC n (x - x₀, 0)) (toC n (w (γ t), 0))) t := fun t ht => by
      obtain ⟨h1, h2⟩ := hw.1 (γ t) (hγ t ht)
      have h3 : HasDerivAt (fun t => ((w (γ t), 0) : ED n × ED n)) (fderiv ℝ w (γ t) (x - x₀), 0) t := (h1.hasFDerivAt.comp_hasDerivAt t (hγd t)).prodMk (hasDerivAt_const t 0)
      rw [h2] at h3
      have h4 := (cL n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h3
      have h5 : (cL n).toContinuousLinearMap (omega (Phi n) (dv n) m (γ t, 0) (x - x₀, 0) (w (γ t), 0)) = _ := omega_toC n m _ _ _
      rw [h5] at h4; exact h4
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bp (L (toC n (γ t, 0))) (toC n (w (γ t), 0))) 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun t => bp (L (toC n (γ t, 0))) (toC n (w (γ t), 0))) (∑ k, ((-1 * OmD m (toC n (γ t, 0)) (toC n (x - x₀, 0)) (L (toC n (γ t, 0))) k) * toC n (w (γ t), 0) k +
          L (toC n (γ t, 0)) k * OmD m (toC n (γ t, 0)) (toC n (x - x₀, 0)) (toC n (w (γ t), 0)) k)) t :=
        HasDerivAt.fun_sum fun k _ => (hL.along (γ := fun t => toC n (γ t, 0)) (mem_UC n (hγ t ht) 0) (hz t) k).mul ((hasDerivAt_pi.1 (hWd t ht)) k)
      convert h1 using 1
      have h2 := OmD_symm m (toC n (γ t, 0)) (toC n (x - x₀, 0)) (L (toC n (γ t, 0))) (toC n (w (γ t), 0))
      unfold bp at h2
      rw [Finset.sum_add_distrib, ← h2, ← Finset.sum_add_distrib]
      exact (Finset.sum_eq_zero fun k _ => by ring).symm
    have h3 := constant_of_has_deriv_right_zero (f := fun t => bp (L (toC n (γ t, 0))) (toC n (w (γ t), 0))) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
    simpa [γ] using h3
  funext k
  obtain ⟨L, h3, h4⟩ := fl_exists (-1) m (UC_open n) (UC_convex n) (UC_reg n) (mem_UC n hx 0) (Pi.single k 1)
  have h5 := pair_const (UC_convex n) h4 hΦ (mem_UC n h0 0) (mem_UC n hx 0)
  have h6 := key L h4
  rw [h, ← h6, h3] at h5
  simpa [bp, Pi.single_apply] using h5

/-- the phase of the wall `j` in the definition of `SIG_1` -/
noncomputable def ph (χ : Fin n → Bool) (m : ℕ) (j : Fin n) : ℂ := if χ j then Complex.I ^ m else 1

omit hn in
theorem ph_ne (χ : Fin n → Bool) (m : ℕ) (j : Fin n) : ph n χ m j ≠ 0 := by
  unfold ph; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]

/-- **The sentence on one real point of the chamber.** There are wall flat fields `w_j` and one point `z` of the open chamber with all coordinates
not zero, such that the dual basis `ℓ_j` of `w_j(z)`, turned by the phase, has real periods. -/
def BaseReal (χ : Fin n → Bool) (m : ℕ) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∃ w : Fin n → ED n → ED n, (∀ j, IsWallFlat (Phi n) (dv n) m j (w j)) ∧ ∃ z ∈ chamber (dv n), (∀ k, z k ≠ 0) ∧
    ∃ ℓ : Fin n → CV n, (∀ i j, bp (ℓ i) (toC n (w j z, 0)) = if i = j then e / ph n χ m j else 0) ∧ ∀ j, HV m (toC n (z, 0)) (ℓ j)

omit hn in
theorem dual_expand {ℓ w : Fin n → CV n} {p : Fin n → ℂ} (hp : ∀ j, p j ≠ 0) (h : ∀ i j, bp (ℓ i) (w j) = if i = j then p j else 0) (z : CV n) (k : Fin n) :
    z k = ∑ j, bp z (w j) / p j * ℓ j k := by
  classical
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => ℓ i k
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => w j k / p j
  have h1 : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : ∑ k, A i k * B k j = bp (ℓ i) (w j) / p j := by
      unfold bp; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by simp [A, B, mul_div_assoc]
    rw [h2, h]; split_ifs
    · exact div_self (hp j)
    · exact zero_div _
  have h3 : B * A = 1 := mul_eq_one_comm.1 h1
  have h4 : z k = ∑ i, z i * (1 : Matrix (Fin n) (Fin n) ℂ) i k := by simp [Matrix.one_apply]
  rw [h4, ← h3]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold bp; rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [A, B, Matrix.of_apply]; ring

set_option maxHeartbeats 1600000 in
/-- **From one real point to all points of `SIG_1`.** -/
theorem point_of_base {χ : Fin n → Bool} {m : ℕ} (hm : Odd m) (H : BaseReal n χ m) : PointPeriods n χ m := by
  classical
  have hn0 := hn.out
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := hm.pos
  obtain ⟨e, he, w, hw, z₀, hz₀, hz₀0, ℓ, hℓ, hHV⟩ := H
  have hkp : kp n m = ((m * (n - 1 : ℕ) + 1 : ℝ) : ℂ) := by unfold kp; push_cast; ring
  have hkp0 : kp n m ≠ 0 := by
    rw [hkp]; exact_mod_cast (by positivity : (0 : ℝ) < m * (n - 1 : ℕ) + 1).ne'
  refine ⟨e * kp n m, mul_ne_zero he hkp0, fun X hX => ?_⟩
  by_cases hX0 : toC n X = 0
  · exact Or.inl hX0
  refine Or.inr ?_
  obtain ⟨c, hc, ⟨v, δ, hδ, hst⟩, hval⟩ := hX
  have hz₀U : toC n (z₀, 0) ∈ UC n := mem_UC n hz₀ 0
  choose Φ₀ h1 h2 using fun j => fl_exists 1 m (UC_open n) (UC_convex n) (UC_reg n) hz₀U (toC n (w j z₀, 0))
  choose L₀ h3 h4 using fun j => fl_exists (-1) m (UC_open n) (UC_convex n) (UC_reg n) hz₀U (ℓ j)
  have hp0 : ∀ j, e / ph n χ m j ≠ 0 := fun j => div_ne_zero he (ph_ne n χ m j)
  have hℓ0 : ∀ j, ℓ j ≠ 0 := fun j h => hp0 j (by rw [← if_pos (rfl : j = j) (α := ℂ) (t := e / ph n χ m j) (e := 0), ← hℓ j j, h]; simp [bp])
  have hne : ∀ j, ∀ z ∈ UC n, L₀ j z ≠ 0 := fun j z hz => fl_ne (UC_open n) (UC_convex n) (UC_reg n) (h4 j) hz₀U (by rw [h3]; exact hℓ0 j) hz
  let C : ℝ → CV n := fun t => toC n (c t)
  have hCc : ContinuousOn C (Icc 0 1) := (cL n).continuous.comp_continuousOn hc.cont
  have hCd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt C (toC n (deriv c t)) t := fun t ht =>
    (cL n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hc.diff t ht).hasDerivAt
  have hC0 : c 0 = ((c 0).1, 0) := by rw [← hc.start_real]
  have hCr : ∀ t ∈ Ico (0 : ℝ) 1, C t ∈ RegS n := fun t ht => reg_toC n (hc.regular t ht)
  have hC0U : C 0 ∈ UC n := by simp only [C]; rw [hC0]; exact mem_UC n hc.start_mem 0
  have i01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  obtain ⟨S, hS0, hS1, hSU⟩ : ∃ S, 0 < S ∧ S ≤ 1 ∧ ∀ t ∈ Ico 0 S, C t ∈ UC n := by
    have h5 := (hCc 0 i01).eventually ((UC_open n).mem_nhds hC0U)
    rw [eventually_nhdsWithin_iff] at h5
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    exact ⟨min ε 1, by positivity, min_le_right _ _, fun t ht => h6 t (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_left _ _))
      ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩⟩
  have St0 : St m C (fun j => toC n (w j (c 0).1, 0)) (fun i j => if i = j then e / ph n χ m j else 0) 0 S (UC n) Φ₀ L₀ (fun j t => Φ₀ j (C t)) :=
    { T0 := le_refl _, TS := hS0, S1 := hS1, op := UC_open n, cv := UC_convex n, rg := UC_reg n, inU := hSU, fl := h2, dl := h4, ne := hne
      hv := fun j => HV_convex hm (UC_open n) (UC_convex n) (UC_reg n) (h4 j) (hne j) hz₀U (fun k h => hz₀0 k (congrArg Complex.re h)) (by rw [h3]; exact hHV j)
      bpc := fun i j z hz => by rw [pair_const (UC_convex n) (h4 i) (h2 j) hz₀U hz, h1, h3]; exact hℓ i j
      w0 := fun j => by simp only [C]; rw [hC0]; exact wall_eq n (hw j) (h2 j) hz₀ hc.start_mem (h1 j)
      wc := fun j t ht => ((h2 j).cont (hSU t ht)).comp_continuousWithinAt ((hCc t ⟨ht.1, ht.2.le.trans hS1⟩).mono fun s hs => ⟨hs.1, hs.2.le.trans hS1⟩)
      wd := fun j t ht => fl_curve (h2 j) (hSU t ⟨ht.1.le, ht.2⟩) (hCd t ⟨ht.1, ht.2.trans_le hS1⟩).differentiableAt
      wΦ := fun j t _ => rfl }
  set x := toC n X with hx
  set vv := toC n v with hvv
  have hC : ∀ s : ℝ, 0 ≤ s → s ≤ δ → C (1 - s) = x + (s : ℂ) • vv := by
    intro s hs hs2
    simp only [C]
    rw [hst (1 - s) ⟨by linarith, by linarith⟩, sub_sub_cancel]
    rw [← cL_apply, map_add, map_smul]
    funext k; simp [cL_apply, x, vv]
  obtain ⟨V, hVo, hVc, hVr, ε, hε, hεδ, hVin⟩ := ray_convex (x := x) (v := vv) (δ := min δ 1) (by positivity) (fun s hs => by
    rw [← hC s hs.1.le (hs.2.trans (min_le_left _ _))]
    exact hCr _ ⟨by linarith [hs.2.trans (min_le_right δ 1)], by linarith [hs.1]⟩)
  obtain ⟨T, Φ, L, W, hτT, HT⟩ := St0.reach hm hCc (fun t ht => (hCd t ht).differentiableAt) hCr (τ := 1 - ε) (by linarith) hVo hVc hVr (fun t ht => by
    have h5 := hVin (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← hC (1 - t) (by linarith [ht.2]) (by linarith [ht.1, hεδ, min_le_left δ 1]), sub_sub_cancel] at h5
    exact h5)
  set δ₂ := 1 - T with hδ₂
  have hδ₂0 : 0 < δ₂ := by have := HT.TS; linarith
  have hδ₂ε : δ₂ ≤ ε := by linarith
  let z : ℝ → CV n := fun s => x + (s : ℂ) • vv
  have hzV : ∀ s ∈ Ioc 0 δ₂, z s ∈ V := fun s hs => hVin s ⟨hs.1, hs.2.trans hδ₂ε⟩
  have hzC : ∀ s ∈ Ioc 0 δ₂, C (1 - s) = z s := fun s hs => hC s hs.1.le ((hs.2.trans hδ₂ε).trans (hεδ.trans (min_le_left _ _)))
  have hlim : ∀ j, ∃ y : ℝ, Tendsto (fun s => bp (z s) (Φ j (z s))) (𝓝[>] 0) (𝓝 (kp n m * y / ph n χ m j)) := by
    intro j
    have hflat : IsFlatAlong (Phi n) (dv n) m c (fun t => (cL n).symm (W j t)) := by
      refine ⟨(cL n).symm.continuous.comp_continuousOn (HT.wc j), fun t ht => ?_⟩
      have h5 := (cL n).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (HT.wd j t ht)
      rw [(hCd t ht).deriv] at h5
      have h6 : OmD m (C t) (toC n (deriv c t)) (W j t) = cL n (omega (Phi n) (dv n) m (c t) (deriv c t) ((cL n).symm (W j t))) := by
        rw [cL_apply, omega_toC]; congr 1
      rw [h6] at h5
      have h7 : (cL n).symm.toContinuousLinearMap (cL n (omega (Phi n) (dv n) m (c t) (deriv c t) ((cL n).symm (W j t)))) = omega (Phi n) (dv n) m (c t) (deriv c t) ((cL n).symm (W j t)) := (cL n).symm_apply_apply _
      rw [h7] at h5; exact h5
    obtain ⟨y, hy⟩ := hval j (w j) (hw j) _ hflat (by
      show (cL n).symm (W j 0) = _
      rw [HT.w0 j]; exact (cL n).symm_apply_apply _)
    refine ⟨y, ?_⟩
    have hs : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => 1 - s := by fun_prop
        have h5 := this.tendsto 0
        rw [sub_zero] at h5; exact h5.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : (0 : ℝ) < s := hs
        show 1 - s < 1; linarith
    have h5 := ((hy.comp hs).const_mul (kp n m)).div_const (ph n χ m j)
    refine h5.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₂0] with s hs2
    have h6 : (1 - s) ∈ Ico T 1 := ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
    have h7 : (1 + m * ((2 * n - 2 : ℕ) : ℂ) / 2) = kp n m := by
      unfold kp
      rw [show 2 * n - 2 = 2 * (n - 1) by omega]; push_cast; ring
    simp only [Function.comp]
    rw [h7, cdot_toC, ← cL_apply n ((cL n).symm _), (cL n).apply_symm_apply, HT.wΦ j _ h6]
    show kp n m * (ph n χ m j * (bp (C (1 - s)) (Φ j (C (1 - s))) / kp n m)) / ph n χ m j = _
    rw [hzC s hs2]
    have := ph_ne n χ m j
    field_simp
  choose y hy using hlim
  have hdr := drift (m := m) (x := x) (v := vv) hδ₂0 (z := z) (fun s k => by simp [z]) (fun s hs j k hjk => hVr (hzV s hs) j k hjk)
    (l := fun j s => L j (z s)) (fun j s hs k => by
      have hγ : HasDerivAt z vv s := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const vv).const_add x
        simpa [z] using this
      have := (HT.dl j).along (γ := z) (hzV s hs) hγ k
      rwa [neg_one_mul] at this)
    (φ := fun j s => bp (z s) (Φ j (z s)) / (e / ph n χ m j)) (fun s hs k => dual_expand n hp0 (fun i j => HT.bpc i j _ (hzV s hs)) (z s) k)
    (c := fun j => kp n m * y j / e) (fun j => by
      have h5 := (hy j).div_const (e / ph n χ m j)
      have h6 : kp n m * y j / ph n χ m j / (e / ph n χ m j) = kp n m * y j / e := by
        have := ph_ne n χ m j; field_simp
      rwa [h6] at h5)
  let r : Fin n → ℝ := fun j => (m * (n - 1 : ℕ) + 1) * y j
  let Lr : CV n → CV n := fun z => ∑ j, (r j : ℂ) • L j z
  have hLr : Tendsto (fun s => Lr (z s)) (𝓝[>] 0) (𝓝 (e • x)) := by
    have h5 := hdr.const_smul e
    refine h5.congr' (Eventually.of_forall fun s => ?_)
    funext k
    simp only [Lr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [r]; push_cast; rw [hkp]; push_cast; field_simp
  have hLrc : ∀ z ∈ V, ContinuousAt Lr z := fun z hz => by
    have : ∀ j ∈ (Finset.univ : Finset (Fin n)), ContinuousAt (fun z => (r j : ℂ) • L j z) z := fun j _ => by
      have h5 : ContinuousAt (fun z => L j z) z := (HT.dl j).cont hz
      exact h5.const_smul (r j : ℂ)
    exact tendsto_finsetSum _ this
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, ∀ k, k ≠ k₀ → ¬ (x k = 0 ∧ vv k = 0) := by
    by_cases h : ∃ k, x k = 0 ∧ vv k = 0
    · obtain ⟨k₀, h5, h6⟩ := h
      refine ⟨k₀, fun k hk ⟨h7, h8⟩ => ?_⟩
      exact (hVr (hzV δ₂ ⟨hδ₂0, le_refl _⟩) k₀ k (Ne.symm hk)).1 (by simp [z, h5, h6, h7, h8])
    · push Not at h
      exact ⟨⟨0, by omega⟩, fun k _ h5 => h k h5.1 h5.2⟩
  have hpert : ∀ s : ℝ, ∃ z' : CV n, s ∈ Ioc 0 δ₂ → z' ∈ V ∧ (∀ k, k ≠ k₀ → z' k = x k + s * vv k) ∧ ‖Lr z' - Lr (z s)‖ ≤ s ∧
      ((¬(x k₀ = 0 ∧ vv k₀ = 0) ∧ z' k₀ = x k₀ + s * vv k₀) ∨ (x k₀ = 0 ∧ vv k₀ = 0 ∧ ‖z' k₀‖ ≤ s ^ 2 ∧ z' k₀ ≠ 0)) := by
    intro s
    by_cases hs : s ∈ Ioc 0 δ₂
    swap
    · exact ⟨0, fun h => (hs h).elim⟩
    by_cases h5 : x k₀ = 0 ∧ vv k₀ = 0
    · let g : ℝ → CV n := fun a => Function.update (z s) k₀ (a : ℂ)
      have hg0 : g 0 = z s := by
        simp only [g]; rw [Complex.ofReal_zero]
        have : z s k₀ = 0 := by simp [z, h5.1, h5.2]
        rw [← this, Function.update_eq_self]
      have hgc : Continuous g := by
        refine continuous_pi fun k => ?_
        by_cases hk : k = k₀
        · subst hk; simp only [g, Function.update_self]; exact Complex.continuous_ofReal
        · simp only [g, Function.update_of_ne hk]; exact continuous_const
      have e1 : ∀ᶠ a in 𝓝 0, g a ∈ V := hgc.continuousAt.eventually_mem (hVo.mem_nhds (by rw [hg0]; exact hzV s hs))
      have e2 : ∀ᶠ a in 𝓝 0, ‖Lr (g a) - Lr (z s)‖ < s := by
        have h6 : ContinuousAt (fun a => ‖Lr (g a) - Lr (z s)‖) 0 := by
          have h7 : ContinuousAt (fun a => Lr (g a)) 0 := ContinuousAt.comp_of_eq (f := g) (g := Lr) (hLrc (z s) (hzV s hs)) hgc.continuousAt hg0
          exact (h7.sub continuousAt_const).norm
        refine h6.eventually (gt_mem_nhds ?_)
        show ‖Lr (g 0) - Lr (z s)‖ < s
        rw [hg0, sub_self, norm_zero]; exact hs.1
      obtain ⟨a, ⟨h6, h7⟩, h8⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (pow_pos hs.1 2))).exists (f := 𝓝[>] (0 : ℝ))
      refine ⟨g a, fun _ => ⟨h6, fun k hk => by simp [g, z, Function.update_of_ne hk], h7.le, Or.inr ⟨h5.1, h5.2, ?_, ?_⟩⟩⟩
      · simp only [g, Function.update_self, Complex.norm_real, Real.norm_of_nonneg h8.1.le]; exact h8.2
      · simp only [g, Function.update_self]; exact_mod_cast h8.1.ne'
    · exact ⟨z s, fun _ => ⟨hzV s hs, fun k _ => by simp [z], by simp [hs.1.le], Or.inl ⟨h5, by simp [z]⟩⟩⟩
  choose z' hz' using hpert
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 δ₂ := Ioc_mem_nhdsGT hδ₂0
  have hco : ∀ k, ¬ (x k = 0 ∧ vv k = 0) → ∀ᶠ s : ℝ in 𝓝[>] 0, x k + s * vv k ≠ 0 := by
    intro k hk
    by_cases hv0 : vv k = 0
    · have hx0 : x k ≠ 0 := fun h => hk ⟨h, hv0⟩
      exact Eventually.of_forall fun s => by rw [hv0, mul_zero, add_zero]; exact hx0
    · filter_upwards [ne_right (-(x k) / vv k).re] with s hs h5
      apply hs
      have : -(x k) / vv k = s := by rw [div_eq_iff hv0]; linear_combination -h5
      rw [this, Complex.ofReal_re]
  have hRay : Ray x vv z' k₀ := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hev] with s hs using (hz' s hs).2.1
    · filter_upwards [hev] with s hs
      rcases (hz' s hs).2.2.2 with h5 | h5
      · exact Or.inl h5.2
      · exact Or.inr ⟨h5.1, h5.2.1, h5.2.2.1⟩
    · have h5 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ¬ (x k = 0 ∧ vv k = 0) → x k + s * vv k ≠ 0 := eventually_all.2 fun k => by
        by_cases h : x k = 0 ∧ vv k = 0
        · exact Eventually.of_forall fun _ h' => (h' h).elim
        · exact (hco k h).mono fun _ h' _ => h'
      filter_upwards [hev, h5] with s hs h6 k
      by_cases hk : k = k₀
      · subst hk
        rcases (hz' s hs).2.2.2 with h7 | h7
        · rw [h7.2]; exact h6 k h7.1
        · exact h7.2.2.2
      · rw [(hz' s hs).2.1 k hk]; exact h6 k (hk₀ k hk)
  have hLz' : Tendsto (fun s => Lr (z' s)) (𝓝[>] 0) (𝓝 (e • x)) := by
    have h5 : Tendsto (fun s => Lr (z' s) - Lr (z s)) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hev.mono fun s hs => (hz' s hs).2.2.1) ?_
      exact (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h6 := h5.add hLr
    simpa using h6
  let yy : ℝ → CV n := fun s k => Lr (z' s) k - e * z' s k
  have hyy : Tendsto yy (𝓝[>] 0) (𝓝 0) := by
    have h5 := hLz'.sub (hRay.lim.const_smul e)
    rw [sub_self] at h5
    exact h5
  have hHS : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ h, HS m e (z' s) (yy s) h := by
    filter_upwards [hev, hRay.ne, hLz'.eventually_ne (smul_ne_zero he hX0)] with s hs h5 h6
    have hV' := (hz' s hs).1
    obtain ⟨R, hR, ha, hb⟩ := Sp_ex (hVr hV') h5 3 (by norm_num)
    have hSp : Sp R (z' s) := ⟨ha, hb⟩
    exact HV.scalar hn1 hm1 hR hSp h6 (HV.sum hm1 hR hSp Finset.univ (l := fun j => L j (z' s)) (fun j => HT.hv j _ hV' h5) r) e
  let h : ℝ → ℂ → ℝ := fun s => if H : ∃ h, HS m e (z' s) (yy s) h then H.choose else fun _ => 0
  refine end_hasHeight hn1 hm1 (mul_ne_zero he hkp0) hX0 hRay hyy (h := h) ?_
  filter_upwards [hHS] with s hs
  simp only [h, dif_pos hs]; exact hs.choose_spec

/-- **POSODD for D_n from one real point.** -/
theorem posodd_of_base (m : ℕ) (hm : Odd m) (H : ∀ χ, IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ → BaseReal n χ m) :
    REDS.POSODDS (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) m :=
  posodd_of_point n m hm.pos fun χ hχ => point_of_base n hm (H χ hχ)

end DNPOS
