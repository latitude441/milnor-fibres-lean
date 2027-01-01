/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ChainUp
public import Library.MilnorTools.StAApply

@[expose] public section

/-!
# The walk of a cluster: the reflections of one period and the vectors `y`

HAND PROOF. Let `γ` be the bipartite Coxeter element, `h` its order, and `x(v)` the solution of `x -
γ x = v`. A root has lifts with integer times. A cluster, listed by `a`, gives at each time `p` the
set of the lifts of its members with this time; they are orthogonal, and `C_p` is the product of
their reflections. For a lift `a'` of a member at the time `t` let `x'` be the lift of its vector
`x`; then `x' - γ x' = a'`. (1) One factor. `C_p x' = x'` for `p < t < p + h + 2`, and `C_p γ x' = γ
x'` for `t < p < t + h + 2`: by the compatibility of the cluster `x'`, or `γ x'`, is orthogonal to
all roots of `C_p` (`CR_low`, `CR_high`). For `p = t` the map `C_t` exchanges `x'` and `γ x'`
(`CR_at`, `CR_at'`). Each `C_p` is an involution (`CR_inv`). (2) The walk upward. By (1) the product
of the factors from the time `s` onward leaves `x'` as it is until the time `t`, and after it gives
`γ x'`, for at most `h + 2` factors. The product of `h + 2` consecutive factors is `γ`. These are
the lemmas `run_before`, `run_after` and `run_end` for the walk (`fwalk_run`). (3) The vectors `y`.
Let a lift `b'` of a positive root `b`, at the time `t_b`, be `∑ g_i a'_i`, with lifts `a'_i` in the
window from `t_b - h` to `t_b + 1`. Put `y^s = ∑ g_i z_i`, where `z_i` is `x'_i` if the time of
`a'_i` is at least `s`, and `γ x'_i` if not. The sum `∑ g_i x'_i` is the lift of `x(b)`, because the
map from a root to its vector `x` is linear (`xexp`). With `x'_i - γ x'_i = a'_i` the two formulas
for `y^s` in the statement follow term by term. (4) The walk downward. `C_s y^(s+1) = y^s`
(`CR_yv`): compare term by term, by the three cases of (1). The case that (1) does not cover is a
lift with the time `t_b + 1`; its coefficient is 0 (`last_zero`), by the lemma `coef_zero` on the
coefficients at the last time of a window: the lifts at the time `t_b + 1` pair to 0 with `b'`.
Start at `s = t_b + 2`, where all `z_i` are `γ x'_i`, and use induction on the number of steps.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The hypotheses are that `W` is finite and irreducible with a two-colouring, and that
`a` lists a cluster.
-/

namespace FANCUTF

open F1 F16 F74 FANCHAR FANTRUNC

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The Coxeter element `γ` of the bipartite sequence, as a map of `V`. -/
noncomputable def gam (χ : Bicolouring cs) (v : B →₀ ℝ) : B →₀ ℝ := F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v

/-- `C_{s+n-1} ⋯ C_{s+1} C_s v`, a product of `n` factors, for the cluster `C` listed by `a`. -/
noncomputable def fwalk (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : ℕ → (B →₀ ℝ)
  | 0 => v
  | n + 1 => CR χ a (s + n) (fwalk χ a s v n)

/-- The vector `y^s_C(b)`: `N i` is the number of the lift of the label `a i` in the window of `b`, and `g i` is the coefficient `G_ab` at this lift. -/
noncomputable def yv (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) (N : B → ℤ) (g : B → ℝ) : B →₀ ℝ :=
  ∑ i, g i • (if s ≤ time χ (a i) (N i) then lft χ (N i) (xv χ (a i)) else gam χ (lft χ (N i) (xv χ (a i))))

end Defs

def UNIT_FANCUTF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a : B → B →₀ ℝ, Lists χ a →
      (∀ (s : ℤ) (i : B) (m : ℤ), s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → ∀ n : ℕ, n ≤ χ.order + 2 →
        fwalk χ a s (lft χ m (xv χ (a i))) n = if s + n ≤ time χ (a i) m then lft χ m (xv χ (a i)) else gam χ (lft χ m (xv χ (a i)))) ∧
      ((∀ (s : ℤ) (v : B →₀ ℝ), fwalk χ a s v (χ.order + 2) = gam χ v) ∧ ∀ (p : ℤ) (v : B →₀ ℝ), CR χ a p (CR χ a p v) = v) ∧
      ∀ b ∈ aPos cs, ∀ (n : ℤ) (N : B → ℤ) (g : B → ℝ),
        (∀ i, time χ b n - χ.order ≤ time χ (a i) (N i) ∧ time χ (a i) (N i) ≤ time χ b n + 1) → lft χ n b = ∑ i, g i • lft χ (N i) (a i) →
        ∀ s : ℤ, time χ b n - χ.order - 1 ≤ s → s ≤ time χ b n + 2 →
          yv χ a s N g = gam χ (lft χ n (xv χ b)) + (∑ i, if s ≤ time χ (a i) (N i) then g i • lft χ (N i) (a i) else 0) ∧
          yv χ a s N g = lft χ n (xv χ b) - (∑ i, if time χ (a i) (N i) < s then g i • lft χ (N i) (a i) else 0) ∧
          yv χ a s N g = walk χ a (time χ b n + 2) (gam χ (lft χ n (xv χ b))) (time χ b n + 2 - s).toNat

end FANCUTF

namespace FANCUTF

open F1 F16 F74 FANCHAR FANTRUNC SGAL SGAL.Gal

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the lifts of the cluster, at every time -/
noncomputable def CC (a : B → B →₀ ℝ) : ℤ → Finset (B →₀ ℝ) := CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ))

variable {a : B → B →₀ ℝ} (ha : Lists χ a)

include ha in
theorem clu : Clu (SGINST.gal cs χ hM) (CC cs χ hM a) := by
  obtain ⟨Γ, hP, -⟩ := pr cs χ hM ha ha
  exact clu_CL _ hP.hA

include ha in
theorem mC (i : B) (m : ℤ) : lft χ m (a i) ∈ CC cs χ hM a (time χ (a i) m) := by
  obtain ⟨Γ, hP, -⟩ := pr cs χ hM ha ha
  exact hP.memA.mpr ⟨i, m, rfl, rfl⟩

include ha in
theorem mC_iff {t : ℤ} {v : B →₀ ℝ} : v ∈ CC cs χ hM a t ↔ ∃ i, ∃ m : ℤ, t = time χ (a i) m ∧ v = lft χ m (a i) := by
  obtain ⟨Γ, hP, -⟩ := pr cs χ hM ha ha
  exact hP.memA

theorem lX (m : ℤ) (v : B →₀ ℝ) : lft χ m (xv χ v) = (SGINST.gal cs χ hM).X (lft χ m v) := (X_lft cs χ m v).symm

theorem gc (v : B →₀ ℝ) : gam χ v = (SGINST.gal cs χ hM).c v := rfl

include hM ha in
theorem inj_win (N : B → ℤ) (s : ℤ) (h0 : ∀ i, s ≤ time χ (a i) (N i)) (h1 : ∀ i, time χ (a i) (N i) ≤ s + χ.order + 1) :
    Function.Injective fun i => lft χ (N i) (a i) := by
  intro i i' h
  have hC := clu cs χ hM ha
  by_contra hne
  have m1 := mC cs χ hM ha i (N i)
  have m2 := mC cs χ hM ha i' (N i')
  simp only at h
  rw [← h] at m2
  have hL := (SGINST.gal cs χ hM).wt_self (hC.sub _ m1)
  have k1 := h0 i; have k2 := h1 i; have k3 := h0 i'; have k4 := h1 i'
  rcases lt_trichotomy (time χ (a i) (N i)) (time χ (a i') (N i')) with hlt | heq | hlt
  · have := hC.van _ _ _ _ m1 m2 hlt (by rw [SGINST.gal_h]; linarith)
    rw [hL] at this; exact one_ne_zero this
  · have hNN : N i = N i' := by
      have b1 := FANFLIP.ap cs χ hM ha i; have b2 := FANFLIP.ap cs χ hM ha i'
      unfold time at heq
      have hLp : (0 : ℤ) < χ.order + 2 := by positivity
      by_contra hn
      rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
    rw [hNN] at h
    exact hne (ha.1 ((SGINST.deck cs χ hM).inj _ h))
  · have := hC.van _ _ _ _ m2 m1 hlt (by rw [SGINST.gal_h]; linarith)
    rw [hL] at this; exact one_ne_zero this

include hM ha in
theorem CR_low {i : B} {m p : ℤ} (h0 : p < time χ (a i) m) (h1 : time χ (a i) m < p + (χ.order + 2)) :
    CR χ a p (lft χ m (xv χ (a i))) = lft χ m (xv χ (a i)) := by
  have hC := clu cs χ hM ha
  rw [CR_eq cs χ hM ha, lX cs χ hM]
  refine rf_fix fun x hx => ?_
  rw [(SGINST.gal cs χ hM).symm]
  exact hC.van _ _ _ _ hx (mC cs χ hM ha i m) h0 h1

include hM ha in
theorem CR_high {i : B} {m p : ℤ} (h0 : time χ (a i) m < p) (h1 : p < time χ (a i) m + (χ.order + 2)) :
    CR χ a p (gam χ (lft χ m (xv χ (a i)))) = gam χ (lft χ m (xv χ (a i))) := by
  have hC := clu cs χ hM ha
  rw [CR_eq cs χ hM ha, lX cs χ hM, gc cs χ hM]
  refine rf_fix fun x hx => ?_
  rw [(SGINST.gal cs χ hM).euler, hC.van _ _ _ _ (mC cs χ hM ha i m) hx h0 h1, neg_zero]

include hM ha in
theorem CR_at (i : B) (m : ℤ) : CR χ a (time χ (a i) m) (lft χ m (xv χ (a i))) = gam χ (lft χ m (xv χ (a i))) := by
  have hC := clu cs χ hM ha
  rw [CR_eq cs χ hM ha, lX cs χ hM, gc cs χ hM]
  have := run_after hC (time χ (a i) m) 0 (j := lft χ m (a i)) (by simpa using mC cs χ hM ha i m) 1 (by omega) (by omega)
  rw [run_succ, run_zero, Nat.cast_zero, add_zero] at this
  exact this

include hM ha in
theorem CR_inv (p : ℤ) (v : B →₀ ℝ) : CR χ a p (CR χ a p v) = v := by
  rw [CR_eq cs χ hM ha, CR_eq cs χ hM ha]; exact rf_invol ((clu cs χ hM ha).sub p) v

include hM ha in
theorem CR_at' (i : B) (m : ℤ) : CR χ a (time χ (a i) m) (gam χ (lft χ m (xv χ (a i)))) = lft χ m (xv χ (a i)) := by
  rw [← CR_at cs χ hM ha, CR_inv cs χ hM ha]

include hM ha in
theorem CR_sum (p : ℤ) (g : B → ℝ) (f : B → B →₀ ℝ) : CR χ a p (∑ i, g i • f i) = ∑ i, g i • CR χ a p (f i) := by
  simp only [CR_eq cs χ hM ha, map_sum, map_smul]

include hM ha in
theorem CR_neg (p : ℤ) (v : B →₀ ℝ) : CR χ a p (-v) = -CR χ a p v := by
  simp only [CR_eq cs χ hM ha, map_neg]

include ha in
theorem fwalk_run (s : ℤ) (v : B →₀ ℝ) (n : ℕ) : fwalk χ a s v n = (SGINST.gal cs χ hM).run (CC cs χ hM a) s n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ← ih]; exact CR_eq cs χ hM ha _ _

include hM ha in
theorem last_zero {b : B →₀ ℝ} (hb : b ∈ aPos cs) {n : ℤ} {N : B → ℤ} {g : B → ℝ}
    (hN : ∀ i, time χ b n - χ.order ≤ time χ (a i) (N i) ∧ time χ (a i) (N i) ≤ time χ b n + 1) (hg : lft χ n b = ∑ i, g i • lft χ (N i) (a i))
    {i : B} (hi : time χ (a i) (N i) = time χ b n + 1) : g i = 0 := by
  have hC := clu cs χ hM ha
  have hinj := inj_win cs χ hM ha N (time χ b n - χ.order) (fun i => (hN i).1) (fun i => by linarith [(hN i).2])
  refine coef_zero hC _ hinj (fun i => time χ (a i) (N i)) (fun i => mC cs χ hM ha i _) (time χ b n - χ.order) (fun i => (hN i).1)
    (fun i => by have := (hN i).2; rw [SGINST.gal_h]; linarith) g hg (time χ b n + 1) (fun i' hi' => ?_) i hi.ge
  have e : time χ (a i') (N i') = time χ b n + 1 := le_antisymm (hN i').2 hi'
  exact (SGINST.gal cs χ hM).wt_adj (e ▸ hC.sub _ (mC cs χ hM ha i' _)) (mem_Fr cs χ hM hb n)

theorem gam_sum (g : B → ℝ) (f : B → B →₀ ℝ) : gam χ (∑ i, g i • f i) = ∑ i, g i • gam χ (f i) := by
  unfold gam; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem sub_gam (m : ℤ) (v : B →₀ ℝ) : lft χ m (xv χ v) - gam χ (lft χ m (xv χ v)) = lft χ m v := FANFLIP.lft_sub cs χ m v

include hM in
theorem xexp {b : B →₀ ℝ} {n : ℤ} {N : B → ℤ} {g : B → ℝ} (hg : lft χ n b = ∑ i, g i • lft χ (N i) (a i)) :
    lft χ n (xv χ b) = ∑ i, g i • lft χ (N i) (xv χ (a i)) := by
  rw [lX cs χ hM, hg, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, lX cs χ hM]

include hM ha in
/-- one step of the walk on the vectors `y` -/
theorem CR_yv {b : B →₀ ℝ} (hb : b ∈ aPos cs) {n : ℤ} {N : B → ℤ} {g : B → ℝ}
    (hN : ∀ i, time χ b n - χ.order ≤ time χ (a i) (N i) ∧ time χ (a i) (N i) ≤ time χ b n + 1) (hg : lft χ n b = ∑ i, g i • lft χ (N i) (a i))
    {s : ℤ} (h0 : time χ b n - χ.order - 1 ≤ s) (h1 : s ≤ time χ b n + 1) : CR χ a s (yv χ a (s + 1) N g) = yv χ a s N g := by
  unfold yv
  rw [CR_sum cs χ hM ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : g i = 0
  · rw [hz, zero_smul, zero_smul]
  have hl : time χ (a i) (N i) ≠ time χ b n + 1 := fun h => hz (last_zero cs χ hM ha hb hN hg h)
  have k := hN i
  congr 1
  rcases lt_trichotomy s (time χ (a i) (N i)) with h | h | h
  · rw [ite_eq_left (by omega), ite_eq_left h.le]
    exact CR_low cs χ hM ha h (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left h.le, h]
    exact CR_at' cs χ hM ha i (N i)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact CR_high cs χ hM ha h (by omega)

end

theorem unitProof_FANCUTF : UNIT_FANCUTF := by
  intro B W _ _ M _ _ cs hM χ a ha
  have hC := clu cs χ hM ha
  refine ⟨fun s i m h0 h1 n hn => ?_, ⟨fun s v => ?_, CR_inv cs χ hM ha⟩, fun b hb n N g hN hg s h0 h1 => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = time χ (a i) m - s := ⟨(time χ (a i) m - s).toNat, Int.toNat_of_nonneg (by linarith)⟩
    have hm : lft χ m (a i) ∈ CC cs χ hM a (s + n0) := by rw [hn0, add_sub_cancel]; exact mC cs χ hM ha i m
    rw [fwalk_run cs χ hM ha, lX cs χ hM, gc cs χ hM]
    split_ifs with h
    · exact run_before hC s n0 (by rw [SGINST.gal_h]; omega) hm n (by omega)
    · exact run_after hC s n0 hm n (by omega) hn
  · rw [fwalk_run cs χ hM ha]; exact run_end hC s v
  · rw [xexp cs χ hM hg, gam_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [← smul_add, ← sub_gam cs χ (N i) (a i), add_sub_cancel]
    · rw [add_zero]
  · rw [xexp cs χ hM hg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s ≤ time χ (a i) (N i)
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), sub_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.1 h), ← smul_sub, ← sub_gam cs χ (N i) (a i), sub_sub_cancel]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = time χ b n + 2 - s := ⟨(time χ b n + 2 - s).toNat, Int.toNat_of_nonneg (by linarith)⟩
    rw [← hk, Int.toNat_natCast]
    obtain rfl : s = time χ b n + 2 - k := by omega
    clear h1 hk
    induction k with
    | zero =>
      change _ = gam χ (lft χ n (xv χ b))
      unfold yv
      rw [xexp cs χ hM hg, gam_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (by have := (hN i).2; push_cast; omega)]
    | succ k ih =>
      change _ = CR χ a (time χ b n + 2 - (k + 1)) (walk χ a (time χ b n + 2) (gam χ (lft χ n (xv χ b))) k)
      push_cast at h0 ⊢
      rw [← ih (by omega), show time χ b n + 2 - (k : ℤ) = time χ b n + 2 - (k + 1) + 1 by ring]
      exact (CR_yv cs χ hM ha hb hN hg (by omega) (by omega)).symm

end FANCUTF
