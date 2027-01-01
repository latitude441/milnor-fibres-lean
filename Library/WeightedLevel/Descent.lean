/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Descent through a compact band without critical points

`f` is a real function of class C^1 on a finite-dimensional real normed space.
`band`: if `df` is nowhere 0 on the compact band `a' ≤ f ≤ b` and `a' < a`, then there is a homotopy `H` of the whole space, from
the identity, that does not increase `f` below `b`, moves `{f ≤ b}` into `{f ≤ a}` and fixes `{f ≤ a'}`.
`below`: the same for the open sublevel `{f < 0}`, if each band `a' ≤ f ≤ b` with `b < 0` is compact and has no critical point.

HAND PROOF. Let `V = -∑ df(e_i) e_i`, so `df(V) = -∑ df(e_i)^2 < 0` in the band. By compactness there are `m, τ > 0` with
`df_{x + s V(x)}(V(x)) ≤ -m` for `x` in the band and `0 ≤ s ≤ τ`. One step is `S_t(x) = x + t τ φ(x) V(x)`, where `φ` is 0 for `f ≤ a'` and 1 for
`a ≤ f`. It lowers `f` by at least `t τ φ(x) m`. A fixed number of steps is enough. For `below`, compose the homotopies of the bands
`[2^(-j) a', 2^(-j-1) a']` with one common time; the composition is locally finite.
-/

noncomputable section
namespace WLevel
open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- minus the gradient in a fixed basis -/
def vf (f : E → ℝ) (x : E) : E := -∑ i, (fderiv ℝ f x (Module.finBasis ℝ E i)) • Module.finBasis ℝ E i

theorem vf_cont {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (vf f) := by
  have h := hf.continuous_fderiv one_ne_zero
  unfold vf
  exact (continuous_finsetSum _ fun i _ => (h.clm_apply continuous_const).smul continuous_const).neg

theorem vf_neg {f : E → ℝ} {x : E} (h : fderiv ℝ f x ≠ 0) : fderiv ℝ f x (vf f x) < 0 := by
  have h1 : fderiv ℝ f x (vf f x) = -∑ i, (fderiv ℝ f x (Module.finBasis ℝ E i)) ^ 2 := by
    unfold vf
    rw [map_neg, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, sq]
  rw [h1, neg_lt_zero]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h2 => h ?_
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2.symm
  have h4 : (fderiv ℝ f x).toLinearMap = 0 := (Module.finBasis ℝ E).ext fun i => by
    simpa using h3 i (Finset.mem_univ i)
  ext v
  exact LinearMap.congr_fun h4 v

/-- the cutoff: 0 outside `[a', b']`, and 1 on `[a, b]` -/
def cu (a' a b b' r : ℝ) : ℝ := max 0 (min 1 (min ((r - a') / (a - a')) ((b' - r) / (b' - b))))
variable {a' a b b' r : ℝ}
theorem cu_cont (a' a b b' : ℝ) : Continuous (cu a' a b b') := by unfold cu; fun_prop
theorem cu_nn (a' a b b' r : ℝ) : 0 ≤ cu a' a b b' r := le_max_left _ _
theorem cu_le (a' a b b' r : ℝ) : cu a' a b b' r ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cu_zero (h : a' < a) (hr : r ≤ a') : cu a' a b b' r = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))))
theorem cu_zero' (h : b < b') (hr : b' ≤ r) : cu a' a b b' r = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))))
theorem cu_one (h : a' < a) (h' : b < b') (hr : a ≤ r) (hr' : r ≤ b) : cu a' a b b' r = 1 := by
  unfold cu
  rw [min_eq_left (le_min ((one_le_div (by linarith)).2 (by linarith)) ((one_le_div (by linarith)).2 (by linarith))), max_eq_right zero_le_one]

/-- one step of the descent -/
def stp (f : E → ℝ) (c : ℝ → ℝ) (τ t : ℝ) (x : E) : E := x + (t * τ * c (f x)) • vf f x

theorem stp_cont {f : E → ℝ} (hf : ContDiff ℝ 1 f) {c : ℝ → ℝ} (hc : Continuous c) (τ : ℝ) : Continuous fun p : ℝ × E => stp f c τ p.1 p.2 := by
  unfold stp
  have h1 := hc.comp (hf.continuous.comp (continuous_snd (X := ℝ) (Y := E)))
  exact continuous_snd.add (((continuous_fst.mul continuous_const).mul h1).smul ((vf_cont hf).comp continuous_snd))

theorem itr_cont {S : ℝ × E → E} (hS : Continuous S) (k : ℕ) : Continuous fun p : ℝ × E => (fun x => S (p.1, x))^[k] p.2 := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    have h : (fun p : ℝ × E => (fun x => S (p.1, x))^[k + 1] p.2) = fun p => S (p.1, (fun x => S (p.1, x))^[k] p.2) := by
      funext p; rw [Function.iterate_succ_apply']
    rw [h]
    exact hS.comp (continuous_fst.prodMk ih)

theorem step_ex {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a' b : ℝ} (hK : IsCompact {x | a' ≤ f x ∧ f x ≤ b})
    (hr : ∀ x, a' ≤ f x → f x ≤ b → fderiv ℝ f x ≠ 0) :
    ∃ m τ : ℝ, 0 < m ∧ 0 < τ ∧ ∀ x, a' ≤ f x → f x ≤ b → ∀ s, 0 ≤ s → s ≤ τ → f (x + s • vf f x) ≤ f x - m * s := by
  have cV := vf_cont hf
  have cD := hf.continuous_fderiv one_ne_zero
  have cg : Continuous fun x => fderiv ℝ f x (vf f x) := cD.clm_apply cV
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ {x | a' ≤ f x ∧ f x ≤ b}, fderiv ℝ f x (vf f x) < -m := by
    rcases Set.eq_empty_or_nonempty {x | a' ≤ f x ∧ f x ≤ b} with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x0, hx0, h0⟩ := hK.exists_isMaxOn h cg.continuousOn
      have h1 := vf_neg (hr x0 hx0.1 hx0.2)
      exact ⟨-(fderiv ℝ f x0 (vf f x0)) / 2, by linarith, fun x hx => by
        have h2 : fderiv ℝ f x (vf f x) ≤ fderiv ℝ f x0 (vf f x0) := h0 hx
        linarith⟩
  have cG : Continuous fun p : ℝ × E => fderiv ℝ f (p.2 + p.1 • vf f p.2) (vf f p.2) :=
    (cD.comp (continuous_snd.add (continuous_fst.smul (cV.comp continuous_snd)))).clm_apply (cV.comp continuous_snd)
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ {x | a' ≤ f x ∧ f x ≤ b}, fderiv ℝ f (x + s • vf f x) (vf f x) < -m := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : (fun p : ℝ × E => fderiv ℝ f (p.2 + p.1 • vf f p.2) (vf f p.2)) (0, x) < -m := by simpa using hm' x hx
    exact cG.continuousAt.eventually_lt continuousAt_const h2
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨m, ε / 2, hm, by positivity, fun x h3 h4 s hs hs' => ?_⟩
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (x + r • vf f x)) (fderiv ℝ f (x + r • vf f x) (vf f x)) r := fun r => by
    have h5 : HasDerivAt (fun r : ℝ => x + r • vf f x) (vf f x) r := by
      simpa using ((hasDerivAt_id r).smul_const (vf f x)).const_add x
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r h5
  have h5 := (convex_Icc (0 : ℝ) s).image_sub_le_mul_sub_of_deriv_le (f := fun r : ℝ => f (x + r • vf f x)) (C := -m)
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    (fun r hr' => by
      rw [interior_Icc] at hr'
      rw [(hd r).deriv]
      refine (h2 ?_ x ⟨h3, h4⟩).le
      rw [Real.dist_eq, sub_zero, abs_of_pos hr'.1]
      linarith [hr'.2]) 0 ⟨le_refl _, hs⟩ s ⟨hs, le_refl _⟩ hs
  simp only [zero_smul, add_zero, sub_zero] at h5
  linarith

/-- **a compact band without critical points** -/
theorem band {f : E → ℝ} (hf : ContDiff ℝ 1 f) (ha : a' < a) (hb : b < b') (hK : IsCompact {x | a' ≤ f x ∧ f x ≤ b'})
    (hr : ∀ x, a' ≤ f x → f x ≤ b' → fderiv ℝ f x ≠ 0) :
    ∃ H : ℝ × E → E, Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ t x, 0 ≤ t → t ≤ 1 → f (H (t, x)) ≤ f x) ∧
      (∀ x, f x ≤ b → f (H (1, x)) ≤ a) ∧ ∀ t x, f x ≤ a' → H (t, x) = x := by
  obtain ⟨m, τ, hm, hτ, key⟩ := step_ex hf hK hr
  have hmt : 0 < m * τ := by positivity
  let c := cu a' a b b'
  have c0 : ∀ r, 0 ≤ c r := cu_nn a' a b b'
  have one : ∀ t x, 0 ≤ t → t ≤ 1 → f (stp f c τ t x) ≤ f x - m * (t * τ * c (f x)) := by
    intro t x h0 h1
    by_cases h : a' ≤ f x ∧ f x ≤ b'
    · have h2 : t * τ * c (f x) ≤ τ := by
        have := mul_le_mul (mul_le_of_le_one_left hτ.le h1) (cu_le a' a b b' (f x)) (c0 _) hτ.le
        linarith
      exact key x h.1 h.2 _ (mul_nonneg (mul_nonneg h0 hτ.le) (c0 _)) h2
    · have h3 : c (f x) = 0 := by
        rcases le_or_gt a' (f x) with h4 | h4
        · exact cu_zero' hb (not_le.1 fun h5 => h ⟨h4, h5⟩).le
        · exact cu_zero ha h4.le
      unfold stp; rw [h3]; simp
  have mono : ∀ t x, 0 ≤ t → t ≤ 1 → f (stp f c τ t x) ≤ f x := fun t x h0 h1 => by
    have h2 := one t x h0 h1
    have h3 : 0 ≤ m * (t * τ * c (f x)) := mul_nonneg hm.le (mul_nonneg (mul_nonneg h0 hτ.le) (c0 _))
    linarith
  have itm : ∀ (k : ℕ) t x, 0 ≤ t → t ≤ 1 → f ((stp f c τ t)^[k] x) ≤ f x := by
    intro k
    induction k with
    | zero => intro t x _ _; exact le_refl _
    | succ k ih =>
      intro t x h0 h1
      rw [Function.iterate_succ_apply']
      exact (mono t _ h0 h1).trans (ih t x h0 h1)
  have low : ∀ (k : ℕ) x, f x ≤ b → f ((stp f c τ 1)^[k] x) ≤ max a (f x - k * (m * τ)) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have h2 := ih x hx
      have h3 := itm k 1 x zero_le_one le_rfl
      have h4 := one 1 ((stp f c τ 1)^[k] x) zero_le_one le_rfl
      rcases le_total (f ((stp f c τ 1)^[k] x)) a with h | h
      · exact le_max_of_le_left ((mono 1 _ zero_le_one le_rfl).trans h)
      · rw [show c (f ((stp f c τ 1)^[k] x)) = 1 from cu_one ha hb h (h3.trans hx), one_mul, mul_one] at h4
        rcases le_max_iff.1 h2 with h5 | h5
        · exact le_max_of_le_left (by linarith)
        · refine le_max_of_le_right ?_
          push_cast
          linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / (m * τ))
  rw [div_le_iff₀ hmt] at hk
  refine ⟨fun p => (stp f c τ p.1)^[k] p.2, itr_cont (stp_cont hf (cu_cont a' a b b') τ) k, fun x => ?_, fun t x => itm k t x, fun x hx => ?_, fun t x h => ?_⟩
  · have : stp f c τ 0 = id := by funext y; simp [stp]
    show (stp f c τ 0)^[k] x = x
    rw [this]; simp
  · refine (low k x hx).trans (max_le le_rfl ?_)
    linarith
  · have h1 : stp f c τ t x = x := by unfold stp; rw [show c (f x) = 0 from cu_zero ha h]; simp
    exact Function.iterate_fixed h1 k

/-- **the open sublevel**: the bands accumulate at the level 0 -/
theorem below {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a : ℝ} (ha : a < 0) (hK : ∀ b, b < 0 → IsCompact {x | 2 * a ≤ f x ∧ f x ≤ b})
    (hr : ∀ x, 2 * a ≤ f x → f x < 0 → fderiv ℝ f x ≠ 0) :
    ∃ H : ℝ × E → E, ContinuousOn H (univ ×ˢ {x | f x < 0}) ∧ (∀ x, f x < 0 → H (0, x) = x) ∧ (∀ t x, 0 ≤ t → t ≤ 1 → f x < 0 → f (H (t, x)) ≤ f x) ∧
      ∀ x, f x < 0 → f (H (1, x)) ≤ a := by
  let c : ℕ → ℝ := fun j => a / 2 ^ j
  have c0 : ∀ j, c j < 0 := fun j => div_neg_of_neg_of_pos ha (by positivity)
  have cs : ∀ j, c (j + 1) = c j / 2 := fun j => by simp only [c, pow_succ]; field_simp
  have cle : ∀ j, c j ≤ c (j + 1) := fun j => by rw [cs]; linarith [c0 j]
  have cm : Monotone c := monotone_nat_of_le_succ cle
  have ca : c 0 = a := by simp [c]
  have h1 : ∀ j, ∃ H : ℝ × E → E, Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ t x, 0 ≤ t → t ≤ 1 → f (H (t, x)) ≤ f x) ∧
      (∀ x, f x ≤ c (j + 1) → f (H (1, x)) ≤ c j) ∧ ∀ t x, f x ≤ 2 * c j → H (t, x) = x := fun j => by
    have h2 : 2 * a ≤ 2 * c j := by have := cm (Nat.zero_le j); rw [ca] at this; linarith
    refine band (b' := c (j + 2)) hf (by linarith [c0 j]) (by rw [cs (j + 1)]; linarith [c0 (j + 1)]) ?_ fun x h3 h4 => hr x (h2.trans h3) (h4.trans_lt (c0 _))
    exact (hK _ (c0 (j + 2))).of_isClosed_subset ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const))
      fun x hx => ⟨h2.trans hx.1, hx.2⟩
  choose h hc h0 hm hl hfx using h1
  let R : ℕ → ℝ → E → E := fun J => Nat.rec (fun _ x => x) (fun j r t x => r t (h j (t, x))) J
  have Rs : ∀ J t x, R (J + 1) t x = R J t (h J (t, x)) := fun _ _ _ => rfl
  have Rc : ∀ J, Continuous fun p : ℝ × E => R J p.1 p.2 := fun J => by
    induction J with
    | zero => exact continuous_snd
    | succ J ih => exact ih.comp (continuous_fst.prodMk (hc J))
  have R0 : ∀ J x, R J 0 x = x := fun J => by
    induction J with
    | zero => intro x; rfl
    | succ J ih => intro x; rw [Rs, h0, ih]
  have Rm : ∀ J t x, 0 ≤ t → t ≤ 1 → f (R J t x) ≤ f x := fun J => by
    induction J with
    | zero => intro t x _ _; exact le_rfl
    | succ J ih => intro t x t0 t1; rw [Rs]; exact (ih t _ t0 t1).trans (hm J t x t0 t1)
  have Rl : ∀ J x, f x ≤ c J → f (R J 1 x) ≤ a := fun J => by
    induction J with
    | zero => intro x hx; rw [ca] at hx; exact hx
    | succ J ih => intro x hx; rw [Rs]; exact ih _ (hl J x hx)
  have Re : ∀ J K t x, J ≤ K → f x ≤ 2 * c J → R K t x = R J t x := fun J K t x hJ hx => by
    induction K, hJ using Nat.le_induction with
    | base => rfl
    | succ K hJK ih => rw [Rs, hfx K t x (by have := cm hJK; linarith), ih]
  have ct : Tendsto c atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul a
    rw [mul_zero] at this
    refine this.congr fun j => ?_
    simp only [c]; rw [one_div, inv_pow]; rfl
  have ex : ∀ x, f x < 0 → ∃ J, f x < 2 * c J := fun x hx => by
    have h2 : ∀ᶠ j in atTop, f x / 2 < c j := ct.eventually_const_lt (by linarith)
    obtain ⟨j, hj⟩ := h2.exists
    exact ⟨j, by linarith⟩
  classical
  let Jf : E → ℕ := fun x => if hx : f x < 0 then Nat.find (ex x hx) else 0
  have Js : ∀ x, f x < 0 → f x < 2 * c (Jf x) := fun x hx => by
    simp only [Jf, dif_pos hx]; exact Nat.find_spec (ex x hx)
  have eqn : ∀ J t x, f x < 2 * c J → R (Jf x) t x = R J t x := fun J t x hx => by
    have hx0 : f x < 0 := hx.trans (by linarith [c0 J])
    have h3 := Js x hx0
    rcases le_total (Jf x) J with h4 | h4
    · exact (Re _ _ t x h4 h3.le).symm
    · exact Re _ _ t x h4 hx.le
  refine ⟨fun p => R (Jf p.2) p.1 p.2, ?_, fun x _ => R0 _ x, fun t x t0 t1 _ => Rm _ t x t0 t1, fun x hx => ?_⟩
  · rintro ⟨t, x⟩ ⟨-, hx⟩
    have h3 := Js x hx
    have h4 : (fun p : ℝ × E => R (Jf p.2) p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => R (Jf x) p.1 p.2 := by
      have h5 : ∀ᶠ p : ℝ × E in 𝓝 (t, x), f p.2 < 2 * c (Jf x) :=
        (hf.continuous.comp continuous_snd).continuousAt.eventually_lt continuousAt_const h3
      exact h5.mono fun p hp => eqn _ _ _ hp
    exact ((Rc _).continuousAt.congr h4.symm).continuousWithinAt
  · refine Rl _ x ?_
    linarith [Js x hx, c0 (Jf x)]

end WLevel
end
end
