/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FRSgLim

@[expose] public section

/-!
# The flat fields of the walls, and the dual basis, for type `D` and odd `m`

HAND PROOF. A family `W_i` of wall fields (`WF`) has for each wall `i` a flat field on the open chamber with a period property of the gap between the coordinates `i` and `i+1`; the field for the last wall is the image of the field before it under the change of the sign of the last coordinate. Put `f_i(x) = (x, W_i(x))`.
(1) Linear combinations of flat fields are flat (`RF.lin`), and `f` is linear in the field (`fR_lin`).
(2) `WF_ex`: the field of each gap exists by `gap_field`, and the last one is defined by the change of sign.
(3) `WF.wall`: `f_i` has the limit `0` at each point of the wall `i` of the closed chamber. For the gaps this is `gap_wall`; for the last wall, apply the change of sign.
(4) `coef`: let `g = ∑ c_i f_i` have the limit `0` at the ray `j`, with `j + 2 < n`. This ray is on all the walls other than `j`, so by (3) only the term of `f_j` counts there, and its limit is not `0` (`gap_ray`). So `c_j = 0`.
(5) `WF.indep`: the values of the `W_i` at a point are linearly independent. A relation at one point is a relation of flat fields on the chamber by uniqueness, and the limits at the rays give that the coefficients are `0`. So there is a dual basis (`WF.dual`).
(6) `dual_HV`: let `l ≠ 0` be orthogonal to all `W_j(v₀)` with `j ≠ i`. The boundary value of the primitive with the data `l` changes between two intervals of the same parity by a period. For the step over the gap `j ≠ i`, the period is `(l, W_j(v₀)) = 0`. For the other periods, the period vector is a combination of the `W_j(v₀)` whose coefficient at `i` is `0`, by (4). So the boundary
values are equal on the intervals of one parity, which is the condition of `HV_of_C`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

theorem OmR_lin (m : ℕ) (z ξ : RV n) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (W : ι → RV n) (k : Fin n) :
    OmR m z ξ (fun k => ∑ i ∈ s, c i * W i k) k = ∑ i ∈ s, c i * OmR m z ξ (W i) k := by
  unfold OmR
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem RF.lin {σ : ℝ} {m : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) {W : ι → RV n → RV n} {S : Set (RV n)} (H : ∀ i, RF σ m (W i) S) : RF σ m (fun x k => ∑ i ∈ s, c i * W i x k) S := by
  intro x hx k
  choose D h1 h2 using fun i => H i x hx k
  refine ⟨∑ i ∈ s, c i • D i, HasFDerivAt.fun_sum fun i _ => (h1 i).const_mul (c i), fun ξ => ?_⟩
  rw [OmR_lin, Finset.mul_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show c i * D i ξ = _
  rw [h2]; ring

theorem fR_lin {ι : Type*} (s : Finset ι) (c : ι → ℝ) (W : ι → RV n → RV n) (x : RV n) : fR (fun x k => ∑ i ∈ s, c i * W i x k) x = ∑ i ∈ s, c i * fR (W i) x := by
  unfold fR bpR
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- the period property of the gap `i` -/
def GapP (m : ℕ) (i k : Fin n) (w : RV n → RV n) : Prop :=
  ∀ z ∈ ChP k, ∀ t₁ t₂, Cut z i.val t₁ → Cut z (i.val + 2) t₂ → ∀ l, Per m z (th i.val) t₁ t₂ l = bpR l (w z)

/-- **The wall flat fields.** -/
structure WF (m : ℕ) (W : Fin n → RV n → RV n) : Prop where
  rf : ∀ i, RF 1 m (W i) (ChR n)
  gp : ∀ i k : Fin n, k.val = i.val + 1 → GapP m i k (W i)
  la : ∀ j k : Fin n, k.val = j.val + 1 → k.val + 1 = n → ∀ x, W k x = sgm (el n) (W j (sgm (el n) x))

theorem WF_ex {m : ℕ} (hm : Odd m) (hn : 2 ≤ n) : ∃ W : Fin n → RV n → RV n, WF m W := by
  classical
  have h1 : ∀ i : Fin n, ∃ w : RV n → RV n, RF 1 m w (ChR n) ∧ ∀ k : Fin n, k.val = i.val + 1 → GapP m i k w := fun i => by
    by_cases h : i.val + 1 < n
    · obtain ⟨w, h2, h3⟩ := gap_field (n := n) hm (j := i) (k := ⟨i.val + 1, h⟩) rfl
      refine ⟨w, h2, fun k hk => ?_⟩
      have : k = ⟨i.val + 1, h⟩ := Fin.ext hk
      rw [this]; exact h3
    · obtain ⟨w, -, h2⟩ := rf_exists 1 m ChR_open ChR_convex ChR_reg (v0_mem (n := n)) 0
      exact ⟨w, h2, fun k hk => by have := k.2; omega⟩
  choose w h2 h3 using h1
  let j₀ : Fin n := ⟨n - 2, by omega⟩
  refine ⟨fun i => if i.val + 1 = n then fun x => sgm (el n) (w j₀ (sgm (el n) x)) else w i, fun i => ?_, fun i k hk => ?_, fun j k hjk hk x => ?_⟩
  · split_ifs
    · exact (h2 j₀).sg el_or fun x hx => el_ChR hx
    · exact h2 i
  · have : ¬ i.val + 1 = n := by have := k.2; omega
    simp only [if_neg this]; exact h3 i k hk
  · have h4 : ¬ j.val + 1 = n := by omega
    have h5 : j = j₀ := Fin.ext (by simp [j₀]; omega)
    simp only [if_pos hk, if_neg h4]; rw [h5]

/-- the wall `i` of the closed chamber -/
def OnW (i : Fin n) (y : RV n) : Prop := (∀ k : Fin n, k.val = i.val + 1 → y i = y k) ∧ (i.val + 1 = n → ∀ j : Fin n, i.val = j.val + 1 → y j + y i = 0)

theorem WF.wall {m : ℕ} (hm : Odd m) (hn : 2 ≤ n) {W : Fin n → RV n → RV n} (H : WF m W) (i : Fin n) {y : RV n} (hy : y ∈ ChC n) (h : OnW i y) : Tendsto (fR (W i)) (𝓝[ChR n] y) (𝓝 0) := by
  by_cases hi : i.val + 1 = n
  · let j : Fin n := ⟨n - 2, by omega⟩
    have hij : i.val = j.val + 1 := by simp [j]; omega
    have h1 : W i = fun x => sgm (el n) (W j (sgm (el n) x)) := funext fun x => H.la j i hij hi x
    rw [h1]
    refine fR_sg_lim (gap_wall hm hij (H.rf j) (H.gp j i hij) (el_ChC hy) ?_)
    have h2 := h.2 hi j hij
    have h3 : ¬ j.val + 1 = n := by omega
    simp only [sgm, el, if_neg h3, if_pos hi]; linarith
  · let k : Fin n := ⟨i.val + 1, by have := i.2; omega⟩
    exact gap_wall hm (k := k) rfl (H.rf i) (H.gp i k rfl) hy (h.1 k rfl)

theorem om_wall {i : Fin n} {j : ℕ} (h : i.val ≠ j) (h' : i.val + 1 = n → j + 2 < n) : OnW i (om j) := by
  refine ⟨fun k hk => ?_, fun hi j' hj' => ?_⟩
  · unfold om; split_ifs <;> first | rfl | omega
  · have := h' hi
    unfold om; split_ifs <;> first | omega | norm_num

theorem nbC {y : RV n} (hy : y ∈ ChC n) : (𝓝[ChR n] y).NeBot := ne_bot_ray fun _ hε => ChC_add hy hε

/-- a relation of flat functions gives the coefficient at the ray `j` -/
theorem coef {m : ℕ} (hm : Odd m) (hn : 2 ≤ n) {W : Fin n → RV n → RV n} (H : WF m W) {c : Fin n → ℝ} {g : RV n → ℝ} (hg : ∀ x ∈ ChR n, g x = ∑ i, c i * fR (W i) x) {j : Fin n} (hj : j.val + 2 < n)
    (h0 : Tendsto g (𝓝[ChR n] (om j.val)) (𝓝 0)) : c j = 0 := by
  classical
  obtain ⟨a, ha⟩ := ff_lim (H.rf j) (om_mem (n := n) j.val)
  have ha0 : a ≠ 0 := gap_ray hm (k := ⟨j.val + 1, by omega⟩) rfl (H.gp j _ rfl) ha
  have h1 : Tendsto (fun x => ∑ i, c i * fR (W i) x) (𝓝[ChR n] (om j.val)) (𝓝 (∑ i, c i * if i = j then a else 0)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    split_ifs with h
    · rw [h]; exact ha
    · exact H.wall hm hn i (om_mem _) (om_wall (fun h2 => h (Fin.ext h2)) fun _ => hj)
  have := nbC (om_mem (n := n) j.val)
  have h2 := tendsto_nhds_unique h0 (h1.congr' (eventually_nhdsWithin_of_forall fun x hx => (hg x hx).symm))
  simp at h2
  exact h2.resolve_right ha0

/-- **The wall flat fields are independent.** -/
theorem WF.indep {m : ℕ} (hm : Odd m) (hn : 2 ≤ n) {W : Fin n → RV n → RV n} (H : WF m W) {z : RV n} (hz : z ∈ ChR n) {c : Fin n → ℝ} (h : ∀ k, ∑ i, c i * W i z k = 0) : ∀ i, c i = 0 := by
  classical
  have h1 : ∀ x ∈ ChR n, (fun k => ∑ i, c i * W i x k) = 0 := fun x hx => by
    have h2 := RF.lin (Finset.univ) c H.rf
    have h3 : RF 1 m (fun _ => (0 : RV n)) (ChR n) := fun x _ k => ⟨0, hasFDerivAt_const _ _, fun ξ => by
      have : OmR m x ξ 0 k = 0 := by unfold OmR; simp
      rw [this]; simp⟩
    exact RF.unique ChR_open ChR_convex ChR_reg h2 h3 hz hx (funext h)
  have h2 : ∀ x ∈ ChR n, ∑ i, c i * fR (W i) x = 0 := fun x hx => by
    rw [← fR_lin]; have h3 := h1 x hx; unfold fR; dsimp only; rw [h3]; simp [bpR]
  have h3 : ∀ j : Fin n, j.val + 2 < n → c j = 0 := fun j hj => coef hm hn H (g := fun _ => 0) (fun x hx => (h2 x hx).symm) hj tendsto_const_nhds
  let j : Fin n := ⟨n - 2, by omega⟩
  let k : Fin n := ⟨n - 1, by omega⟩
  have hjk : k.val = j.val + 1 := by simp [j, k]; omega
  have hk : k.val + 1 = n := by simp [k]; omega
  have hne : j ≠ k := fun h => by rw [h] at hjk; omega
  have two : ∀ f : Fin n → ℝ, ∑ i, c i * f i = c j * f j + c k * f k := fun f => by
    rw [← Finset.sum_pair hne (f := fun i => c i * f i)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [h3 i (by
      have h4 : i.val ≠ n - 2 := fun h => hi.1 (Fin.ext h)
      have h5 : i.val ≠ n - 1 := fun h => hi.2 (Fin.ext h)
      have := i.2; omega), zero_mul]
  obtain ⟨a, ha⟩ := ff_lim (H.rf j) (om_mem (n := n) j.val)
  have ha0 : a ≠ 0 := gap_ray hm hjk (H.gp j k hjk) ha
  have hWk : W k = fun x => sgm (el n) (W j (sgm (el n) x)) := funext fun x => H.la j k hjk hk x
  have hsy : sgm (el n) (om j.val) = om j.val := by
    funext i; unfold sgm el om
    split_ifs <;> first | omega | norm_num
  have hb : Tendsto (fR (W k)) (𝓝[ChR n] (om j.val)) (𝓝 a) := by
    rw [hWk]; exact fR_sg_lim (by rw [hsy]; exact ha)
  have := nbC (om_mem (n := n) j.val)
  have h4 : c j * a + c k * a = 0 := by
    refine tendsto_nhds_unique ((ha.const_mul (c j)).add (hb.const_mul (c k))) ?_
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    dsimp only; rw [← two fun i => fR (W i) x]; exact (h2 x hx).symm
  have h5 : c k = - c j := by
    have : (c j + c k) * a = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right ha0; linarith
  have h6 : c j = 0 := by
    by_contra hc
    refine gap_slope hm hjk hk (H.rf j) (H.gp j k hjk) fun x hx => ?_
    rw [← H.la j k hjk hk x]
    funext i
    have h7 := congrFun (h1 x hx) i
    simp only [Pi.zero_apply] at h7
    rw [two fun l => W l x i, h5] at h7
    have h8 : c j * (W j x i - W k x i) = 0 := by linarith
    have := (mul_eq_zero.1 h8).resolve_left hc; linarith
  intro i
  by_cases hi : i.val + 2 < n
  · exact h3 i hi
  · by_cases hi' : i = j
    · rw [hi', h6]
    · have : i = k := Fin.ext (by
        have h4 : i.val ≠ n - 2 := fun h => hi' (Fin.ext h)
        have := i.2; simp only [k]; omega)
      rw [this, h5, h6, neg_zero]

/-- the dual basis -/
theorem WF.dual {m : ℕ} (hm : Odd m) (hn : 2 ≤ n) {W : Fin n → RV n → RV n} (H : WF m W) {z : RV n} (hz : z ∈ ChR n) :
    ∃ ℓ : Fin n → RV n, (∀ i j, bpR (ℓ i) (W j z) = if i = j then 1 else 0) ∧ ∀ v : RV n, ∀ k, v k = ∑ i, bpR (ℓ i) v * W i z k := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => W i z k
  have hA : LinearIndependent ℝ (fun i => A i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine H.indep hm hn hz fun k => ?_
    have := congrFun hc k
    simpa [A, Finset.sum_apply] using this
  have hu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hA
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hu
  refine ⟨fun i k => A⁻¹ k i, fun i j => ?_, fun v k => ?_⟩
  · have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A hd) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have h2 : bpR (fun k => A⁻¹ k i) (W j z) = ∑ k, A j k * A⁻¹ k i := Finset.sum_congr rfl fun k _ => by simp only [A, Matrix.of_apply]; ring
    rw [h2, h1]; simp [eq_comm]
  · have h1 : ∀ k', ∑ i, A⁻¹ k' i * W i z k = if k' = k then 1 else 0 := fun k' => by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul A hd) k') k
      rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
    unfold bpR
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ k', ∑ i, A⁻¹ k' i * v k' * W i z k = v k' * if k' = k then 1 else 0 := fun k' => by
      rw [← h1 k', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp [h2]

theorem sg_par {a b : ℕ} (h : sg a * (-1) ^ b = 1) : th a = th b ∧ sg a = sg b ∧ (Even a ↔ Even b) := by
  have h1 : Even a ↔ Even b := by
    unfold sg at h; rw [← pow_add] at h
    have := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 h
    exact Nat.even_add.1 this
  refine ⟨by unfold th; simp [h1], ?_, h1⟩
  unfold sg
  by_cases h2 : Even b
  · rw [h2.neg_one_pow, (h1.2 h2).neg_one_pow]
  · rw [(Nat.not_even_iff_odd.1 h2).neg_one_pow, (Nat.not_even_iff_odd.1 fun h3 => h2 (h1.1 h3)).neg_one_pow]

/-- each regular positive parameter has a cut -/
theorem cut_ex {z : RV n} (hz : z ∈ ChR n) (h0 : ∀ i, 0 < z i) {t : ℝ} (ht : 0 < t) (hr : ∀ i, t ≠ z i) : ∃ c ≤ n, Cut z c t := by
  classical
  have hex : ∃ c, ∀ h : c < n, z ⟨c, h⟩ < t := ⟨n, fun h => (lt_irrefl _ h).elim⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun h => (lt_irrefl _ h).elim, ht, fun i hi => ?_, fun i hi => ?_⟩
  · have := Nat.find_min hex hi
    push Not at this
    obtain ⟨h1, h2⟩ := this
    exact lt_of_le_of_ne h2 (hr i)
  · rw [abs_of_pos (h0 i)]
    have hc : Nat.find hex < n := hi.trans_lt i.2
    exact (ChR.le hz (show (⟨_, hc⟩ : Fin n) ≤ i from Fin.le_def.2 hi)).trans_lt (Nat.find_spec hex hc)

/-- the parity index of the wall `i` -/
def pc (i : Fin n) : ℕ := if i.val + 1 < n then i.val + 1 else i.val

/-- **The dual basis has real periods.** -/
theorem dual_HV {m : ℕ} (hm : Odd m) (hn : 2 ≤ n) {W : Fin n → RV n → RV n} (H : WF m W) {R : ℝ} (hR : 0 < R) (hSp : Sp R (Zc (v0 n)))
    {i : Fin n} {l : RV n} (hl0 : l ≠ 0) (hl : ∀ j, j ≠ i → bpR l (W j (v0 n)) = 0) : HV m (Zc (v0 n)) (th (pc i) • Zc l) := by
  classical
  have hz : v0 n ∈ ChR n := v0_mem
  have hP := PrU_pd m (v0 n) l (th_sq (pc i)) (sg_one (pc i))
  set U := PrU m (v0 n) l (th (pc i)) with hU
  refine HV_of_C hm hR hSp hl0 hP (th_or _) ?_ ?_
  ·
    have step : ∀ d c : ℕ, ∀ a b : ℝ, c + 2 * d ≤ n → sg (pc i) * (-1) ^ c = 1 → Cut (v0 n) c a → Cut (v0 n) (c + 2 * d) b → VV U a = VV U b := by
      intro d
      induction d with
      | zero => intro c a b hc hs ha hb; exact VV_cut hm hP (by omega) hs ha hb
      | succ d ih =>
        intro c a b hc hs ha hb
        let j : Fin n := ⟨c + 2 * d, by omega⟩
        let k : Fin n := ⟨c + 2 * d + 1, by omega⟩
        obtain ⟨τ, -, hτ⟩ := cut1 j
        have he := hτ _ hz (v0_pos j)
        rw [ih c a _ (by omega) hs ha he]
        have hs' : sg (pc i) * (-1) ^ j.val = 1 := by
          have hh : (-1 : ℝ) ^ (c + 2 * d) = (-1) ^ c := by rw [pow_add, pow_mul]; simp
          show sg (pc i) * (-1) ^ (c + 2 * d) = 1
          rw [hh]; exact hs
        obtain ⟨p1, p2, p3⟩ := sg_par hs'
        have hji : j ≠ i := fun h => by
          rw [h] at p3
          have h1 : i.val + 1 < n := by rw [← h]; simp only [j]; omega
          rw [pc, if_pos h1, Nat.even_add_one] at p3
          tauto
        have h3 := H.gp j k rfl (v0 n) (v0_memP k) (τ (v0 n)) b he hb l
        rw [hl j hji] at h3
        unfold Per at h3
        rw [← p1] at h3
        exact sub_eq_zero.1 h3
    have cutP : ∀ a : ℝ, 0 < a → PP m (v0 n) (sg (pc i)) a → ∃ c ≤ n, Cut (v0 n) c a ∧ sg (pc i) * (-1) ^ c = 1 := by
      intro a ha hp
      obtain ⟨c, hc, h1⟩ := cut_ex hz v0_pos ha fun i h => hp.rg i (by rw [h]; rfl)
      refine ⟨c, hc, h1, ?_⟩
      by_contra h2
      have h3 : sg (pc i) * (-1) ^ c = -1 := by
        rcases sg_one (pc i) with h | h <;> rcases neg_one_pow_eq_or ℝ c with h' | h' <;> rw [h, h'] at h2 ⊢ <;> first | (norm_num; done) | (exfalso; apply h2; norm_num)
      have h4 : -sg (pc i) * (-1) ^ c = 1 := by linarith
      have h5 := (h1.pp hm hc h4).ps
      have h6 := hp.ps
      have h7 : (((-sg (pc i) : ℝ) : ℂ) * phi m (Zc (v0 n)) a).re = -((sg (pc i) : ℂ) * phi m (Zc (v0 n)) a).re := by push_cast; rw [neg_mul, Complex.neg_re]
      rw [h7] at h5; linarith
    intro a b ha hb hpa hpb
    obtain ⟨c, hc, h1, h2⟩ := cutP a ha hpa
    obtain ⟨c', hc', h1', h2'⟩ := cutP b hb hpb
    have hpar : Even c ↔ Even c' := (sg_par h2).2.2.symm.trans (sg_par h2').2.2
    rcases le_total c c' with h | h
    · obtain ⟨d, hd⟩ : ∃ d, c' = c + 2 * d := by
        have : Even (c' - c) := (Nat.even_sub h).2 hpar.symm
        obtain ⟨d, hd⟩ := this; exact ⟨d, by omega⟩
      subst hd; exact step d c a b hc' h2 h1 h1'
    · obtain ⟨d, hd⟩ : ∃ d, c = c' + 2 * d := by
        have : Even (c - c') := (Nat.even_sub h).2 hpar
        obtain ⟨d, hd⟩ := this; exact ⟨d, by omega⟩
      subst hd; exact (step d c' b a hc h2' h1' h1).symm
  ·
    intro hs
    let k : Fin n := ⟨n - 1, by omega⟩
    have hk : k.val + 1 = n := by simp [k]; omega
    obtain ⟨p1, p2, p3⟩ := sg_par hs
    obtain ⟨r, hr, hr1⟩ := inner_field (n := n) hm k hk
    obtain ⟨g1, g2⟩ := hr1 _ (v0_memP k)
    refine ⟨v0 n k / 2, g1.ps, g1.pp hm le_rfl hs, ?_⟩
    obtain ⟨ℓ, d1, d2⟩ := H.dual hm hn hz
    have h1 : ∀ x ∈ ChR n, r x = fun q => ∑ j, bpR (ℓ j) (r (v0 n)) * W j x q := fun x hx =>
      RF.unique ChR_open ChR_convex ChR_reg hr (RF.lin Finset.univ (fun j => bpR (ℓ j) (r (v0 n))) H.rf) hz hx (funext fun q => d2 _ q)
    have hi : i.val + 2 < n := by
      by_contra h
      have hi2 := i.2
      unfold pc at p3
      split_ifs at p3 with h2
      · have : n = i.val + 1 + 1 := by omega
        have h3 : Even n ↔ Even (i.val + 1 + 1) := iff_of_eq (congrArg Even this)
        rw [Nat.even_add_one (n := i.val + 1)] at h3; tauto
      · have : n = i.val + 1 := by omega
        have h3 : Even n ↔ Even (i.val + 1) := iff_of_eq (congrArg Even this)
        rw [Nat.even_add_one] at h3; tauto
    have h2 : bpR (ℓ i) (r (v0 n)) = 0 := by
      refine coef hm hn H (g := fR r) (c := fun j => bpR (ℓ j) (r (v0 n))) (fun x hx => ?_) hi (inner_wall hm k hr hr1 (om_mem _) ?_)
      · rw [← fR_lin]; unfold fR; dsimp only; rw [← h1 x hx]
      · unfold om; rw [if_neg (by omega)]
    have h3 : bpR l (r (v0 n)) = 0 := by
      have h4 : bpR l (r (v0 n)) = ∑ j, bpR (ℓ j) (r (v0 n)) * bpR l (W j (v0 n)) := by
        have h5 : bpR l (r (v0 n)) = ∑ q, l q * ∑ j, bpR (ℓ j) (r (v0 n)) * W j (v0 n) q := Finset.sum_congr rfl fun q _ => by rw [← d2]
        rw [h5]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show bpR l (W j (v0 n)) = ∑ q, l q * W j (v0 n) q from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [h4]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : j = i
      · rw [h, h2, zero_mul]
      · rw [hl j h, mul_zero]
    have h4 := g2 l
    rw [h3] at h4
    unfold Per at h4
    rw [← p1] at h4
    exact sub_eq_zero.1 h4

end DNPOS
