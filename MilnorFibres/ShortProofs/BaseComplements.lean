/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.NxtShift

/-!
# Lemma A.12

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

Consecutive complements have gaps at most $h$ by (F3), since their times are $D$-periodic and ties would give compatibility. With no intervening lift of the fixed labels, (A.4) forces a step $x\mapsto x[1]$ by root uniqueness in $2h$ times.

Thus in $[-D,-1]$, whose interior contains no fixed lift, we can take $m$ steps backwards from $b$ in (1), or forwards from $\sh^{-1}a=(-2,i)[-m]$, $a=(0,i)$, in (2). The remaining gap in each period has length two and every intervening place is fixed.

Since $d_b=-\alpha_k$, $l_b=c_1\omega_k$ and $d_{(-2,i)}=-c_1\alpha_i$, the two relations are
\[
d_b+\gamma d_b=\sum_i\Gamma_{ik}\alpha_i,\qquad
d_{(-2,i)}+d_a=-\sum_k\Gamma_{ik}\alpha_k,
\]
the first after applying $(-1)^m\gamma$ to (A.4). Independence gives the stated coefficients.

The same proof step by step, with the names of the Lean lemmas:

(1) The labels of `O` form an `m`-cluster (`cl_O`); the lifts have the times `kD` and `kD - 1` (`time`). So no fixed lift has a time strictly between `-D` and `-1` (`no_time`); at `-D` there are the places `sh⁻¹(0,i)`, at `-1` the places `(-1,k)` (`at_D`, `at_1`).
(2) Two consecutive complements have a time difference of at most `h`. If no lift of a fixed label is between, the sum in the relation is empty, `d_x + d_y = 0` and `l_x + l_y = 0`, and the uniqueness of a root in `2h` times gives `y = x[1]` (`empty_step`).
(3) From `b = (-1,k)` take `m` steps backwards in `[-D, -1]` (`down`), from `sh⁻¹ a`, `a = (0,i)`, take `m` steps forwards (`climb`); each next or previous complement exists (`prev_ex`, `next_ex`).
(4) The remaining gap in each period has the length two, and all lifts between are the fixed places in the middle. The two sums `d_b + γ d_b = ∑ Γ_ik α_i` and `d_(-2,i) + d_a = -∑ Γ_ik α_k` and the independence of the simple roots give the coefficients `Γ_ik` (`two_step`, `root_inj`).

FIDELITY STATEMENT

The statement of the paper:

\begin{enumerate}
\item Let $k\in I_1$ and $b=(-1,k)$. For $0\le j<m$ the previous complement of $b[-j]$ among the complements of $O\setminus\{v_k\}$ is $b[-j-1]$, and the sum in (A.4) is empty. The previous complement of $b[-m]$ is $\sh^{-1}b$, with $c_e=\Gamma_{ik}$ at $e=\sh^{-1}(0,i)$, $i\in I_0$.
\item Let $i\in I_0$. The previous complement of $(0,i)$ is $(-2,i)$, with $c_e=\Gamma_{ik}$ at $e=(-1,k)$, $k\in I_1$. For $0\le j<m$ the previous complement of $(-2,i)[-j]$ is $(-2,i)[-j-1]$, with an empty sum, and $(-2,i)[-m]=\sh^{-1}(0,i)$.
\end{enumerate}

The Lean statement:

A cluster is the set of all lifts of its labels, so `O` is the set of the shifts of the places `(0,i)`, `(-1,k)`, and `O ∖ {v_k}` is `Rem O (-1,k)`. `Prev N b p S e c` says: `p` is the previous complement of `b` for `N`, and `d_p + d_b = ∑ c_i d_(e i)`, `l_p + l_b = ∑ c_i l_(e i)`, `i ∈ S`; the vectors `d_e` of a facet are independent, so the lifts that are not named have the number `0`. `dn`, `up` are `x ↦ x[-1]`, `x ↦ x[1]`; `Γ_ik = -⟨α_i, α_k⟩` is `Gam`; `shk (-1)` is `sh⁻¹`.
Clause 1: `O` is an `m`-cluster. Clause 2 is part (1), clause 3 is part (2) of the lemma, in the order of the print, with `(-2,i)[-m] = sh⁻¹(0,i)` at the end. `W` is any finite irreducible Coxeter group and `m ≥ 1` (print: `m ≥ 2`). The relation is given for the vectors `d` and also for the vectors `l`. No difference in content. No theorem is cited.
-/
set_option linter.all false

namespace MilnorFibres.BaseComplements
open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC
open PLZ5 (OC Prev Gam)
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the lifts of `O` have the times `kD` and `kD - 1` -/
theorem time {e : ℤ × B} (h : e ∈ OC χ st m) : ∃ k : ℤ, e.1 = k * Lp χ m ∨ e.1 = k * Lp χ m - 1 := by
  rcases h with ⟨i, -, k, rfl⟩ | ⟨i, -, k, rfl⟩ <;> refine ⟨k, ?_⟩ <;> rw [sh_fst' χ]
  · left; dsimp only; ring
  · right; dsimp only; ring

include hM in
/-- no lift of `O` has a time strictly between `-D` and `-1` -/
theorem no_time (hm : 1 ≤ m) {e : ℤ × B} (h : e ∈ OC χ st m) : ¬ (-Lp χ m < e.1 ∧ e.1 < -1) := by
  obtain ⟨k, hk⟩ := time χ h
  have hh := PERC.two_h hM χ
  have hL := PERC.LL_ge hM χ hm
  rintro ⟨a, b⟩
  have h3 : k ≤ -1 := by
    by_contra h
    have : 0 ≤ k * Lp χ m := mul_nonneg (by omega) (by omega)
    omega
  have h4 : k * Lp χ m ≤ -1 * Lp χ m := mul_le_mul_of_nonneg_right h3 (by omega)
  omega

/-- the lifts of `O` at the time `-D` are the shifted places `(0, i)` -/
theorem at_D (hM : IsIrreducible M) (hm : 1 ≤ m) {e : ℤ × B} (h : e ∈ OC χ st m) (ht : e.1 = -Lp χ m) : ∃ i, χ.colour i = false ∧ e = shk χ st m (-1) (0, i) := by
  have hh := PERC.two_h hM χ
  have hL := PERC.LL_ge hM χ hm
  rcases h with ⟨i, hi, k, rfl⟩ | ⟨i, -, k, rfl⟩ <;> rw [sh_fst' χ] at ht <;> dsimp only at ht
  · have : k = -1 := by
      have : (k + 1) * Lp χ m = 0 := by linear_combination ht
      rcases mul_eq_zero.1 this with h | h <;> omega
    exact ⟨i, hi, by rw [this]⟩
  · exfalso
    have : (k + 1) * Lp χ m = 1 := by linear_combination ht
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with h | h <;> omega

/-- the lifts of `O` at the time `-1` are the places `(-1, k)` -/
theorem at_1 (hM : IsIrreducible M) (hm : 1 ≤ m) {e : ℤ × B} (h : e ∈ OC χ st m) (ht : e.1 = -1) : ∃ i, χ.colour i = true ∧ e = (-1, i) := by
  have hh := PERC.two_h hM χ
  have hL := PERC.LL_ge hM χ hm
  rcases h with ⟨i, hi, k, rfl⟩ | ⟨i, hi, k, rfl⟩ <;> rw [sh_fst' χ] at ht <;> dsimp only at ht
  · exfalso
    have : k * Lp χ m = -1 := by linear_combination ht
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' this with h | h <;> omega
  · have : k = 0 := by
      have : k * Lp χ m = 0 := by linear_combination ht
      rcases mul_eq_zero.1 this with h | h <;> omega
    exact ⟨i, hi, by rw [this, sh_zero']⟩

include hM hst in
/-- **an empty step**: a next complement with no lift of the fixed labels between is `x[1]`, by the uniqueness of a root in `2h` times -/
theorem empty_step {N : Set (ℤ × B)} {p q : ℤ × B} (h : Nxt χ st m N p q) (h0 : ∀ e ∈ N, ¬ (p.1 < e.1 ∧ e.1 < q.1)) : q = up χ st p ∧ dv χ p + dv χ q = 0 ∧ lv χ p + lv χ q = 0 := by
  obtain ⟨κ, h1, -, h3, h4⟩ := h.rel
  have hk : κ = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun e he => h0 e (h1 e he).1 (h1 e he).2
  rw [hk, Finsupp.sum_zero_index] at h3 h4
  refine ⟨?_, h3, h4⟩
  have h5 : lv χ q = lv χ (up χ st p) := by rw [lv_up hM χ hst]; exact eq_neg_of_add_eq_zero_right h4
  exact PERC.same hM χ h.pl' (up_pl' hM χ hst h.pl) h5 (by have := h.hi; show q.1 ≤ p.1 + χ.order; omega) (by have := h.lo; have := PERC.two_h hM χ; show p.1 + χ.order ≤ q.1 + χ.order + 1; omega)

include hM hm hst in
/-- the previous complement of a complement `q` of `N` -/
theorem prev_ex {C : Set (ℤ × B)} {b q : ℤ × B} (hC : IsCl χ st m C) (hb : b ∈ C) (hq : IsCl χ st m (Add χ st m (Rem χ st m C b) q)) : ∃ p, Nxt χ st m (Rem χ st m C b) p q := by
  obtain ⟨-, ⟨p, hp, -⟩⟩ := PERC.flips hM χ hm hst hq (mem_add χ q)
  rw [TUBE.rem_add hM χ hst hC.1 (nin hM χ hst hC.1 hb hq)] at hp
  exact ⟨p, hp⟩

include hM hm hst in
/-- the next complement of a complement `q` of `N` -/
theorem next_ex {C : Set (ℤ × B)} {b q : ℤ × B} (hC : IsCl χ st m C) (hb : b ∈ C) (hq : IsCl χ st m (Add χ st m (Rem χ st m C b) q)) : ∃ p, Nxt χ st m (Rem χ st m C b) q p := by
  obtain ⟨⟨p, hp, -⟩, -⟩ := PERC.flips hM χ hm hst hq (mem_add χ q)
  rw [TUBE.rem_add hM χ hst hC.1 (nin hM χ hst hC.1 hb hq)] at hp
  exact ⟨p, hp⟩

theorem root_inj (w : W) {u v : B →₀ ℝ} (h : F16.CoxeterSystem.geometricRepresentation cs w u = F16.CoxeterSystem.geometricRepresentation cs w v) : u = v := by
  have := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) h
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] using this

include hM hst in
/-- **a step of length two**: all lifts of `N` between are the shifted places `(t + 1, i)`; the two sums and the independence of the simple roots give the numbers `Γ_il` -/
theorem two_step {N : Set (ℤ × B)} {t : ℤ} {l : B} (hl : IsPl χ (t, l)) (k₀ : ℤ) (h : Nxt χ st m N (shk χ st m k₀ (t, l)) (shk χ st m k₀ (t + 2, l)))
    {S : Finset B} (hS : ∀ i, i ∈ S ↔ IsPl χ (t + 1, i)) (hN : ∀ e ∈ N, (shk χ st m k₀ (t, l)).1 < e.1 → e.1 < (shk χ st m k₀ (t + 2, l)).1 → ∃ i ∈ S, e = shk χ st m k₀ (t + 1, i)) :
    dv χ (shk χ st m k₀ (t, l)) + dv χ (shk χ st m k₀ (t + 2, l)) = ∑ i ∈ S, Gam M i l • dv χ (shk χ st m k₀ (t + 1, i)) ∧
    lv χ (shk χ st m k₀ (t, l)) + lv χ (shk χ st m k₀ (t + 2, l)) = ∑ i ∈ S, Gam M i l • lv χ (shk χ st m k₀ (t + 1, i)) := by
  obtain ⟨κ, h1, -, h3, h4⟩ := h.rel
  have hinj : Function.Injective fun i : B => shk χ st m k₀ (t + 1, i) := fun a b hab => by
    have := congrArg (shk χ st m (-k₀)) hab
    simp only [sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
    exact congrArg Prod.snd this
  have key : ∀ F : ℤ × B → B →₀ ℝ, (κ.sum fun e r => r • F e) = ∑ i ∈ S, κ (shk χ st m k₀ (t + 1, i)) • F (shk χ st m k₀ (t + 1, i)) := fun F => by
    rw [← Finset.sum_image (s := S) (g := fun i : B => shk χ st m k₀ (t + 1, i)) (f := fun x => κ x • F x) fun a _ b _ h => hinj h]
    refine Finset.sum_subset (fun e he => ?_) fun e _ he => by dsimp only; rw [Finsupp.notMem_support_iff.1 he, zero_smul]
    obtain ⟨i, hi, rfl⟩ := hN e (h1 e he).1 (h1 e he).2.1 (h1 e he).2.2
    exact Finset.mem_image_of_mem _ hi
  rw [key] at h3 h4
  have hc : ∀ i ∈ S, κ (shk χ st m k₀ (t + 1, i)) = Gam M i l := by
    have e1 := h3
    simp only [dv_sh hM χ hst, sgv_sg] at e1
    have hs : sg ((m : ℤ) * k₀) ≠ 0 := by unfold sg; split_ifs <;> norm_num
    have e2 : dv χ (t, l) + dv χ (t + 2, l) = ∑ i ∈ S, κ (shk χ st m k₀ (t + 1, i)) • dv χ (t + 1, i) := by
      refine root_inj (cs := cs) ((Bicolouring.prod χ false * Bicolouring.prod χ true) ^ k₀) (smul_right_injective _ hs ?_)
      dsimp only
      rw [map_add, smul_add, e1, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]
    rw [BELTM.dv_rel hl] at e2
    have e3 : (∑ e, (if IsPl χ (t + 1, e) then BELTM.cM M e l else 0) • simpleRoot e : B →₀ ℝ) = ∑ i ∈ S, κ (shk χ st m k₀ (t + 1, i)) • simpleRoot i := by
      refine root_inj (cs := cs) (Fw χ (t + 1)) ?_
      rw [e2, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    have sr : ∀ i j : B, (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := fun i j => Finsupp.single_apply
    intro i hi
    have e4 := DFunLike.congr_fun e3 i
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single i, Finset.sum_eq_single i] at e4
    · rw [if_pos ((hS i).1 hi)] at e4
      simp only [Finsupp.smul_apply, sr, if_true, smul_eq_mul, mul_one] at e4
      rw [← e4]; unfold Gam; rw [ip_gf, F16.Glue.geometricForm_simpleRoot_simpleRoot]; unfold BELTM.cM; ring
    · intro j _ hj; rw [Finsupp.smul_apply, sr, if_neg hj, smul_zero]
    · intro h; exact absurd hi h
    · intro j _ hj; rw [Finsupp.smul_apply, sr, if_neg hj, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact ⟨h3.trans (Finset.sum_congr rfl fun i hi => by rw [hc i hi]), h4.trans (Finset.sum_congr rfl fun i hi => by rw [hc i hi])⟩

theorem pl_e {t : ℤ} (ht : t % 2 = 0) (i : B) : IsPl χ (t, i) ↔ χ.colour i = false := by unfold IsPl; simp [ht]
theorem pl_o {t : ℤ} (ht : t % 2 = 1) (i : B) : IsPl χ (t, i) ↔ χ.colour i = true := by unfold IsPl; simp [ht]

include hM hm hst in
/-- the labels of `O` form an `m`-cluster -/
theorem cl_O : IsCl χ st m (OC χ st m) := by
  have : OC χ st m = Joint χ st m (-1) ∅ := by
    ext x; constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨(0, i), (pl_e χ (by norm_num) i).2 hi, Or.inl (by norm_num), h⟩
      · exact ⟨(-1, i), (pl_o χ (by norm_num) i).2 hi, Or.inr (Or.inl ⟨rfl, fun h => h⟩), h⟩
    · rintro ⟨⟨t, i⟩, h1, h2, h3⟩
      rcases h2 with h | h | h
      · have h : t = 0 := by dsimp only at h; omega
        subst h; exact Or.inl ⟨i, (pl_e χ (by norm_num) i).1 h1, h3⟩
      · have h : t = -1 := h.1
        subst h; exact Or.inr ⟨i, (pl_o χ (by norm_num) i).1 h1, h3⟩
      · exact absurd h.2 fun h => h
  rw [this]; exact joint_cl hM χ hm hst (-1) ∅

include hM hm hst in
/-- part (1), the empty steps backwards from `b = (-1, k)` -/
theorem down {k : B} (hk : χ.colour k = true) : ∀ j ≤ m, IsCl χ st m (Add χ st m (Rem χ st m (OC χ st m) (-1, k)) ((dn χ st)^[j] (-1, k))) ∧
    ∀ i < j, Prev χ st m (Rem χ st m (OC χ st m) (-1, k)) ((dn χ st)^[i] (-1, k)) ((dn χ st)^[i + 1] (-1, k)) ∅ (fun i => (0, i)) 0 := by
  have hC := cl_O hM χ hm hst
  have hb : ((-1, k) : ℤ × B) ∈ OC χ st m := Or.inr ⟨k, hk, 0, (sh_zero' χ _).symm⟩
  have hh := PERC.two_h hM χ
  intro j
  induction j with
  | zero => intro _; exact ⟨by rw [Function.iterate_zero_apply, FNUM.add_rem hM χ hst hC.1 hb]; exact hC, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨p, hp⟩ := prev_ex hM χ hm hst hC hb h1
    have ht : ((dn χ st)^[j] (-1, k)).1 = -1 - j * χ.order := by rw [FNUM.dn_pow χ]
    have hj' : ((j : ℤ) + 1) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by omega)
    have hL : Lp χ m = m * χ.order + 2 := rfl
    have hj0 : (0 : ℤ) ≤ j * χ.order := by positivity
    obtain ⟨e1, e2, e3⟩ := empty_step hM χ hst hp fun e he h => no_time hM χ hm he.1 ⟨by have := hp.hi; rw [add_mul] at hj'; omega, by omega⟩
    have e4 : p = (dn χ st)^[j + 1] (-1, k) := by rw [Function.iterate_succ_apply', e1, dn_up hM χ hst]
    rw [e4] at hp e2 e3
    refine ⟨hp.cl, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h2 i h
    · exact ⟨hp, by rw [e2, Finset.sum_empty], by rw [e3, Finset.sum_empty]⟩

include hM hm hst in
/-- part (2), the empty steps forwards from `sh⁻¹ a`, `a = (0, i)` -/
theorem climb {i : B} (hi : χ.colour i = false) : ∀ j ≤ m, IsCl χ st m (Add χ st m (Rem χ st m (OC χ st m) (0, i)) (shk χ st m (-1) ((up χ st)^[j] (0, i)))) ∧
    ∀ r < j, Prev χ st m (Rem χ st m (OC χ st m) (0, i)) (shk χ st m (-1) ((up χ st)^[r + 1] (0, i))) (shk χ st m (-1) ((up χ st)^[r] (0, i))) ∅ (fun k => (-1, k)) 0 := by
  have hC := cl_O hM χ hm hst
  have hb : ((0, i) : ℤ × B) ∈ OC χ st m := Or.inl ⟨i, hi, 0, (sh_zero' χ _).symm⟩
  have hh := PERC.two_h hM χ
  intro j
  induction j with
  | zero => intro _; exact ⟨by rw [Function.iterate_zero_apply, TUBE.add_sh hM χ hst, FNUM.add_rem hM χ hst hC.1 hb]; exact hC, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨p, hp⟩ := next_ex hM χ hm hst hC hb h1
    have ht : (shk χ st m (-1) ((up χ st)^[j] (0, i))).1 = j * χ.order - Lp χ m := by rw [sh_fst' χ, FNUM.up_pow χ]; dsimp only; ring
    have hj' : ((j : ℤ) + 1) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by omega)
    have hL : Lp χ m = m * χ.order + 2 := rfl
    have hj0 : (0 : ℤ) ≤ j * χ.order := by positivity
    obtain ⟨e1, e2, e3⟩ := empty_step hM χ hst hp fun e he h => no_time hM χ hm he.1 ⟨by omega, by have := hp.hi; rw [add_mul] at hj'; omega⟩
    have e4 : p = shk χ st m (-1) ((up χ st)^[j + 1] (0, i)) := by rw [Function.iterate_succ_apply', e1, sh_up hM χ hst]
    rw [e4] at hp e2 e3
    refine ⟨hp.cl', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h2 i h
    · exact ⟨hp, by rw [e2, Finset.sum_empty], by rw [e3, Finset.sum_empty]⟩

/-- Lemma A.12 -/
theorem base_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    IsCl χ st m (OC χ st m) ∧
    -- (1)
    (∀ k, χ.colour k = true →
      (∀ j < m, Prev χ st m (Rem χ st m (OC χ st m) (-1, k)) ((dn χ st)^[j] (-1, k)) ((dn χ st)^[j + 1] (-1, k)) ∅ (fun i => (0, i)) 0) ∧
      Prev χ st m (Rem χ st m (OC χ st m) (-1, k)) ((dn χ st)^[m] (-1, k)) (shk χ st m (-1) (-1, k)) (Finset.univ.filter fun i => χ.colour i = false) (fun i => shk χ st m (-1) (0, i)) (fun i => Gam M i k)) ∧
    -- (2)
    ∀ i, χ.colour i = false →
      Prev χ st m (Rem χ st m (OC χ st m) (0, i)) (0, i) (-2, i) (Finset.univ.filter fun k => χ.colour k = true) (fun k => (-1, k)) (fun k => Gam M i k) ∧
      (∀ j < m, Prev χ st m (Rem χ st m (OC χ st m) (0, i)) ((dn χ st)^[j] (-2, i)) ((dn χ st)^[j + 1] (-2, i)) ∅ (fun k => (-1, k)) 0) ∧
      (dn χ st)^[m] (-2, i) = shk χ st m (-1) (0, i) := by
  have hC := cl_O hM χ hm hst
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = m * χ.order + 2 := rfl
  have hL' := PERC.LL_ge hM χ hm
  refine ⟨hC, fun k hk => ?_, fun i hi => ?_⟩
  · have hb : ((-1, k) : ℤ × B) ∈ OC χ st m := Or.inr ⟨k, hk, 0, (sh_zero' χ _).symm⟩
    obtain ⟨h1, h2⟩ := down hM χ hm hst hk m le_rfl
    refine ⟨h2, ?_⟩
    obtain ⟨p, hp⟩ := prev_ex hM χ hm hst hC hb h1
    have ht : ((dn χ st)^[m] (-1, k)).1 = -1 - m * χ.order := by rw [FNUM.dn_pow χ]
    have ht' : (shk χ st m (-1) (-1, k)).1 = -1 - Lp χ m := by rw [sh_fst' χ]; dsimp only; ring
    have e : shk χ st m (-1) (-1, k) = p := by
      rcases hp.gap (shk χ st m (-1) (-1, k)) (sh_pl' hM χ hst ((pl_o χ (by norm_num) k).2 hk) (-1)) (by rw [TUBE.add_sh hM χ hst, FNUM.add_rem hM χ hst hC.1 hb]; exact hC) (by have := hp.lo; omega) (by omega) with h | h
      · exact h
      · have := congrArg Prod.fst h; omega
    have e' : (dn χ st)^[m] (-1, k) = shk χ st m (-1) (-1 + 2, k) := by
      have := FNUM.sh_dn_m hM χ hst (m := m) ((-1, k) : ℤ × B)
      rw [← this, sh_sh' hM χ hst, neg_add_cancel, sh_zero']
    rw [← e] at hp
    refine ⟨hp, ?_⟩
    rw [e'] at hp ⊢
    exact two_step hM χ hst (t := -1) ((pl_o χ (by norm_num) k).2 hk) (-1) hp (S := Finset.univ.filter fun i => χ.colour i = false) (fun i => by rw [Finset.mem_filter, pl_e χ (by norm_num) i]; simp) fun e he h3 h4 => by
      obtain ⟨i, hi, h⟩ := at_D χ hM hm he.1 (by rw [sh_fst' χ] at h3 h4; dsimp only at h3 h4; omega)
      exact ⟨i, by simp [hi], by simpa using h⟩
  · have hb : ((0, i) : ℤ × B) ∈ OC χ st m := Or.inl ⟨i, hi, 0, (sh_zero' χ _).symm⟩
    obtain ⟨h1, h2⟩ := climb hM χ hm hst hi m le_rfl
    have e0 : shk χ st m (-1) ((up χ st)^[m] (0, i)) = (-2, i) := by rw [FNUM.sh_up_m hM χ hst]; exact Prod.ext (by norm_num) rfl
    have e1 : ∀ j ≤ m, (dn χ st)^[j] (-2, i) = shk χ st m (-1) ((up χ st)^[m - j] (0, i)) := by
      intro j
      induction j with
      | zero => intro _; exact e0.symm
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega), show m - j = (m - (j + 1)) + 1 by omega, Function.iterate_succ_apply', sh_up hM χ hst, dn_up hM χ hst]
    refine ⟨?_, fun j hj => ?_, by rw [e1 m le_rfl, Nat.sub_self]; rfl⟩
    · rw [e0] at h1
      obtain ⟨p, hp⟩ := next_ex hM χ hm hst hC hb h1
      have e : ((0, i) : ℤ × B) = p := by
        rcases hp.gap (0, i) ((pl_e χ (by norm_num) i).2 hi) (by rw [FNUM.add_rem hM χ hst hC.1 hb]; exact hC) (by norm_num) (by have := hp.lo; dsimp only at this ⊢; omega) with h | h
        · have := congrArg Prod.fst h; norm_num at this
        · exact h
      rw [← e] at hp
      have h5 := two_step hM χ hst (t := -2) ((pl_e χ (by norm_num) i).2 hi) 0 (N := Rem χ st m (OC χ st m) (0, i)) (by simpa only [sh_zero', show ((-2 : ℤ) + 2) = 0 by norm_num] using hp) (S := Finset.univ.filter fun k => χ.colour k = true) (fun k => by rw [Finset.mem_filter, pl_o χ (by norm_num) k]; simp) fun e he h3 h4 => by
        obtain ⟨k, hk, h⟩ := at_1 χ hM hm he.1 (by rw [sh_fst' χ] at h3 h4; dsimp only at h3 h4; omega)
        exact ⟨k, by simp [hk], by rw [sh_zero']; simpa using h⟩
      simp only [sh_zero', show ((-2 : ℤ) + 2) = 0 by norm_num, show ((-2 : ℤ) + 1) = -1 by norm_num] at h5
      refine ⟨hp, h5.1.trans (Finset.sum_congr rfl fun k _ => ?_), h5.2.trans (Finset.sum_congr rfl fun k _ => ?_)⟩ <;> unfold Gam <;> rw [ip_symm]
    · have h6 := h2 (m - (j + 1)) (by omega)
      rwa [← e1 (j + 1) (by omega), show m - (j + 1) + 1 = m - j by omega, ← e1 j (by omega)] at h6

#print axioms base_new
end MilnorFibres.BaseComplements
