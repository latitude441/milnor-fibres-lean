/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.FanPerron

@[expose] public section

/-!
# Linear forms with the values p_x f(t_x) on the roots, and a quotient of sines

HAND PROOF. (1) `num_pos`, `quot_mono`: for `0 < a < b` the quotient `sin(aN)/sin(bN)` is strictly increasing in `N` as long as `bN < π`. The numerator of its
derivative is 0 at 0 and has the derivative `(b² - a²) sin(aN) sin(bN) > 0`.

(2) `form`: let `p` be an eigenvector of the matrix of the diagram with eigenvalue `κ`, and let `f(t-1) + f(t+1) = κ f(t)`. Define a linear form on the simple
roots by the values at the first two times. The mesh relation expresses the sum of the roots at the times `t` and `t + 2` of one node by the roots at the time
`t + 1`. So by induction in both directions the form has the value `p_x f(t_x)` on each root.

(3) `mem_Win` describes a window of times by inequalities. `dual`: the images of the simple roots and of the half fundamental weights under one frame are dual
bases.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace FANWEIGHT

open F1 F16 F74 FANPLACE

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- The places `x` with `s ≤ t_x ≤ s + h - 1`. Their roots are the positive roots of frame `s`. -/
noncomputable def Win (χ : Bicolouring cs) (s : ℤ) : Finset (ℤ × B) := ((Finset.Icc s (s + χ.order - 1)) ×ˢ Finset.univ).filter (Pl χ)

end Defs

end FANWEIGHT

namespace FANWEIGHT

open F1 F16 F74 FANPLACE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

theorem num_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) {H : ℝ} (hH : b * H ≤ Real.pi) {N : ℝ} (h0 : 0 < N) (h1 : N < H) :
    0 < a * Real.cos (a * N) * Real.sin (b * N) - b * Real.sin (a * N) * Real.cos (b * N) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x))
      ((b ^ 2 - a ^ 2) * (Real.sin (a * x) * Real.sin (b * x))) x := fun x => by
    have e1 : HasDerivAt (fun x : ℝ => a * x) a x := by simpa using (hasDerivAt_id x).const_mul a
    have e2 : HasDerivAt (fun x : ℝ => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
    have := ((e1.cos.const_mul a).mul e2.sin).sub ((e1.sin.const_mul b).mul e2.cos)
    convert this using 1
    ring
  have hb : 0 < b := ha.trans hab
  have hm : StrictMonoOn (fun x => a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x)) (Set.Icc 0 H) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 H) (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hbx : b * x < Real.pi := (mul_lt_mul_of_pos_left hx.2 hb).trans_le hH
    have hax : a * x < Real.pi := (mul_lt_mul_of_pos_right hab hx.1).trans hbx
    exact mul_pos (by nlinarith) (mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx.1) hax) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hx.1) hbx))
  have := hm ⟨le_rfl, (h0.trans h1).le⟩ ⟨h0.le, h1.le⟩ h0
  simpa using this

theorem quot_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) {H : ℝ} (hH : b * H ≤ Real.pi) : StrictMonoOn (fun N => Real.sin (a * N) / Real.sin (b * N)) (Set.Ioo 0 H) := by
  have hb : 0 < b := ha.trans hab
  have hs : ∀ x ∈ Set.Ioo 0 H, 0 < Real.sin (b * x) := fun x hx => Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hx.1) ((mul_lt_mul_of_pos_left hx.2 hb).trans_le hH)
  have hd : ∀ x ∈ Set.Ioo 0 H, HasDerivAt (fun N => Real.sin (a * N) / Real.sin (b * N))
      ((a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x)) / Real.sin (b * x) ^ 2) x := fun x hx => by
    have e1 : HasDerivAt (fun x : ℝ => a * x) a x := by simpa using (hasDerivAt_id x).const_mul a
    have e2 : HasDerivAt (fun x : ℝ => b * x) b x := by simpa using (hasDerivAt_id x).const_mul b
    have := e1.sin.div e2.sin (hs x hx).ne'
    convert this using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 H) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  exact div_pos (num_pos ha hab hH hx.1 hx.2) (pow_pos (hs x hx) 2)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

/-- The reflection representation. -/
noncomputable abbrev ρr (cs : CoxeterSystem M W) (g : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs g

theorem pl_iff (t : ℤ) (j : B) : Pl χ (t + 1, j) ↔ ¬ Pl χ (t, j) := by
  have := SGINST.tc_succ t
  unfold SGINST.tc at this
  unfold Pl
  simp only
  rw [this]; cases χ.colour j <;> cases decide (t % 2 = 1) <;> decide

theorem pl_iff' (t : ℤ) (j : B) : Pl χ (t - 1, j) ↔ ¬ Pl χ (t, j) := by
  have := pl_iff cs χ (t - 1) j
  rw [sub_add_cancel] at this
  rw [this, not_not]

/-- A linear form with values `p_x f(t_x)` on the roots, for a solution `f` of the recursion. -/
theorem form {p : B → ℝ} {κ : ℝ} (hp : (FANPERRON.Gam M).mulVec p = κ • p) (f : ℤ → ℝ) (hf : ∀ t, f (t - 1) + f (t + 1) = κ * f t) :
    ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ x, Pl χ x → L (dd χ x) = p x.2 * f x.1 := by
  classical
  let val : B → ℝ := fun i => if Pl χ (0, i) then p i * f 0 else -(p i * f (-1))
  let L : (B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ val
  have hL : ∀ i, L (simpleRoot i) = val i := fun i => by simp [L, simpleRoot]
  refine ⟨L, ?_⟩
  have base0 : ∀ i, Pl χ (0, i) → L (dd χ (0, i)) = p i * f 0 := fun i hi => by
    unfold dd; simp only; rw [Fs_zero, F16.Glue.geometricRepresentation_one_apply, hL]; simp only [val]; rw [ite_eq_left hi]
  have base1 : ∀ i, Pl χ (-1, i) → L (dd χ (-1, i)) = p i * f (-1) := fun i hi => by
    have h1 := dd_succ cs χ (t := -1) hi
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, Fs_zero, F16.Glue.geometricRepresentation_one_apply] at h1
    have h2 : dd χ (-1, i) = -simpleRoot i := by rw [h1, neg_neg]
    rw [h2, map_neg, hL]; simp only [val]
    have h3 : ¬ Pl χ (0, i) := by have := (pl_iff' cs χ 0 i).1; rw [zero_sub] at this; exact this hi
    rw [ite_eq_right h3, neg_neg]
  have mesh : ∀ (t : ℤ), (∀ i, Pl χ (t + 1, i) → L (dd χ (t + 1, i)) = p i * f (t + 1)) → ∀ i, Pl χ (t, i) →
      L (dd χ (t + 2, i)) + L (dd χ (t, i)) = p i * (κ * f (t + 1)) := by
    intro t ht i hi
    have h1 := congrArg L (n5 cs χ hi)
    rw [map_add, map_sum] at h1
    rw [h1]
    have h2 := congrFun hp i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [show p i * (κ * f (t + 1)) = (κ * p i) * f (t + 1) by ring, ← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hj : Pl χ (t + 1, j)
    · rw [ht j hj]; unfold Gm FANPERRON.Gam ip; rw [Matrix.of_apply]; ring
    · have h3 : Gm M i j = 0 := by
        unfold Gm ip
        by_cases e : i = j
        · rw [ite_eq_left e]
        · have : Pl χ (t, j) := not_not.1 fun h => hj ((pl_iff cs χ t j).2 h)
          rw [ite_eq_right e, SGINST.form_same cs χ e (by unfold Pl at this hi; rw [this, hi])]; simp
      have h4 : FANPERRON.Gam M i j = 0 := by rw [← h3]; unfold Gm FANPERRON.Gam ip; rw [Matrix.of_apply]
      rw [h3, h4]; ring
  have key : ∀ t : ℤ, (∀ i, Pl χ (t - 1, i) → L (dd χ (t - 1, i)) = p i * f (t - 1)) ∧ ∀ i, Pl χ (t, i) → L (dd χ (t, i)) = p i * f t := by
    intro t
    induction t using Int.induction_on with
    | zero => exact ⟨base1, base0⟩
    | succ n ih =>
      rw [add_sub_cancel_right]
      refine ⟨ih.2, fun i hi => ?_⟩
      have hi' : Pl χ ((n : ℤ) - 1, i) := (pl_iff' cs χ n i).2 ((pl_iff cs χ n i).1 hi)
      have h := mesh ((n : ℤ) - 1) (by rw [sub_add_cancel]; exact ih.2) i hi'
      rw [show (n : ℤ) - 1 + 2 = n + 1 by ring, sub_add_cancel, ih.1 i hi', ← hf] at h
      linarith
    | pred n ih =>
      refine ⟨fun i hi => ?_, ih.1⟩
      have h := mesh (-(n : ℤ) - 1 - 1) (by rw [sub_add_cancel]; exact ih.1) i hi
      have hi' : Pl χ (-(n : ℤ), i) := by have := pl_2 cs χ hi; rwa [show (-(n : ℤ) - 1 - 1, i).1 + 2 = -(n : ℤ) by simp; ring] at this
      rw [show -(n : ℤ) - 1 - 1 + 2 = -(n : ℤ) by ring, sub_add_cancel, ih.2 i hi', ← hf, sub_add_cancel] at h
      linarith
  exact fun x hx => (key x.1).2 x.2 hx

theorem mem_Win {s : ℤ} {x : ℤ × B} : x ∈ Win χ s ↔ Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1 := by
  classical
  simp [Win]; tauto

include hω in
/-- The vectors `F_s α_i` and `F_s ω_i` are dual. -/
theorem dual (s : ℤ) (i j : B) : ip M (ρr cs (Fs χ s) (simpleRoot i)) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω j)) = if i = j then 1 else 0 := by
  unfold ρr
  rw [ip_rep]; unfold ip; rw [map_smul, smul_eq_mul, hω]
  by_cases h : i = j
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]; norm_num

end FANWEIGHT
