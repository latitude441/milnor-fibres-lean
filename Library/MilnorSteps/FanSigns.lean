/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.VecAgree

@[expose] public section

/-! # Signs, compatibility, independence and the root clock at places

The appendix of the paper on parking complexes and Milnor fibres takes these facts, before its fact F1, from its source on the doubled `m`-cluster fan. Here they are proved for each finite irreducible Coxeter group, without a hypothesis and without a cited theorem: `sign_rules`, `pair_gamma`, `compat_iff`, `window_independent`, `root_clock`, `positive_times`, `positive_times_shifted`.

HAND PROOF. The comment of each theorem has its own proof; this is the plan. For a place `x = (t, i)` let `F_t` be the product of the first `t` colour blocks, `l_x = F_t ω_i`, `d_x` its root, and `⟨y|x⟩ = ⟨d_y, l_x⟩`. (1) `⟨y|x⟩` is the coefficient of `d_y` at `F_t α_i` in the basis `F_t α_j` of the time `t`. At the time `t` this is `δ_xy`. The roots of the `h` times from
`t` are the positive roots of this basis, and the roots of the next `h` times are their negatives; with (2) this gives the signs (`sign_rules`). (2) `d_z = (1 - γ) l_z`, so `⟨d_x, γ l_y⟩ = -⟨y|x⟩` (`pair_gamma`). (3) Two choices of lifts with a time difference from `0` to `D - 1` differ by a common shift, which does not change the bracket, so one choice decides the compatibility; the symmetry comes from a shift of one lift by `D` (`compat_iff`). (4) In a window
the matrix of the `⟨z|a⟩` of a cluster is triangular in the time with `1` on the diagonal, so the `d_a` are independent, and so are the `l_a` (`window_independent`). (5) The statement on the `2h` times in (1) says that each root occurs once (`root_clock`). At the times `0` and `1` the basis, up to `c_0`, is the one of the simple roots; this gives `positive_times` and
`positive_times_shifted`.

FIDELITY. The seven theorems state the facts of Appendix A of the paper on parking complexes and Milnor fibres before its fact (F1), with the display (eq:signs). Differences from the print: `compat_iff` also says that lifts in the range exist and that the relation is symmetric, does not ask that the labels are different, and has the hypothesis `hst` that fixes `st` as the map `i ↦ i*`; `window_independent` holds for each window, each
`m ≥ 0` and each index map `st`; `root_clock` also says that each `d_x` is a root; `positive_times` also says that each positive root occurs once. The other statements have no difference. The comment of each theorem gives the printed text. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace PLZ5

open F1 F16 FUSSPL VIII11M FIVEFLIPS

section FanSigns

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

section Frames

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- `c_0 (c_0 v) = v` -/
theorem c0_c0 (v : B →₀ ℝ) : ρ cs (χ.prod false) (ρ cs (χ.prod false) v) = v := by
  rw [← rho_mul, HXT190.colour_prod_sq, rho_one]

/-- `c_0 d_x` is the vector of the frame of the time `t_x` -/
theorem c0_dv (x : ℤ × B) : ρ cs (χ.prod false) (dv χ x) = SGINST.rt cs χ x.1 x.2 := by
  rw [← VIII11J.dd_dv, FANPLACE.dd_rt, c0_c0]

theorem c0_mem {v : B →₀ ℝ} (h : v ∈ roots cs) (w : W) : ρ cs w v ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs w h

theorem dv_root (x : ℤ × B) : dv χ x ∈ roots cs := c0_mem cs (F16.Glue.simpleRoot_mem_roots cs x.2) _

/-- the frame of the time `t` is the set of the `c_0 d_x` with `t_x = t` -/
theorem mem_frame {t : ℤ} {v : B →₀ ℝ} : v ∈ HXT190.frameB cs χ t ↔ ∃ x, IsPl χ x ∧ x.1 = t ∧ ρ cs (χ.prod false) (dv χ x) = v := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨(t, i), hi, rfl, c0_dv cs χ _⟩
  · rintro ⟨⟨s, i⟩, hi, rfl, rfl⟩; exact ⟨i, hi, c0_dv cs χ _⟩

/-- two places with one root and times less than `2h` apart are equal -/
theorem dv_inj (hM : IsIrreducible M) {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : dv χ x = dv χ y) (h1 : x.1 - y.1 < 2 * χ.order) (h2 : y.1 - x.1 < 2 * χ.order) : x = y := by
  have hh := HXT190.frameB_time_unique cs χ (F84.Plugs.hST cs hM χ) ((mem_frame cs χ).2 ⟨x, hx, rfl, rfl⟩) ((mem_frame cs χ).2 ⟨y, hy, rfl, by rw [h]⟩)
  have ht : x.1 = y.1 := by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hh
    have ho := ord_pos hM χ
    have k1 : k < 1 := by by_contra hc; push Not at hc; nlinarith
    have k2 : -1 < k := by by_contra hc; push Not at hc; nlinarith
    obtain rfl : k = 0 := by omega
    omega
  refine Prod.ext ht (SGINST.rt_inj cs χ x.1 ?_)
  rw [← c0_dv, h, c0_dv, ht]

theorem mem_pos_of {t : ℤ} (hM : IsIrreducible M) (v : B →₀ ℝ) : v ∈ HXT190.posSys cs χ t ↔ ∃ x, IsPl χ x ∧ t ≤ x.1 ∧ x.1 ≤ t + χ.order - 1 ∧ ρ cs (χ.prod false) (dv χ x) = v := by
  rw [HXT190.posSys_eq_frames cs χ (F84.Plugs.hST cs hM χ)]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨x, h1, h2, h3⟩ := (mem_frame cs χ).1 h
    exact ⟨x, h1, by omega, by omega, h3⟩
  · rintro ⟨x, h1, h2, h3, h4⟩
    exact ⟨(x.1 - t).toNat, by omega, (mem_frame cs χ).2 ⟨x, h1, by omega, h4⟩⟩

theorem gT_zero : HXT190.gT χ 0 = χ.prod false := by
  have h := HXT190.gT_succ χ 0
  have h1 : HXT190.gT χ (0 + 1) = 1 := by norm_num [HXT190.gT]
  rw [h1] at h
  have h2 : (decide ((0 : ℤ) % 2 = 1)) = false := by decide
  rw [h2] at h
  rw [← mul_one (HXT190.gT χ 0), ← HXT190.colour_prod_sq cs χ false, ← mul_assoc, ← h, one_mul]

theorem gT_one : HXT190.gT χ 1 = 1 := by norm_num [HXT190.gT]

end Frames

/-- THE SIGN RULES (eq:signs), for every finite irreducible Coxeter group and all places `x`, `y`.

Source: paper on parking complexes and Milnor fibres, Appendix A, subsection "What we use about the fan", display (eq:signs).

Hand proof. For a place `x = (t, i)` the number `⟨d_y, l_x⟩ = ⟨d_y, F_t ω_i⟩` is the coefficient of `d_y` at `F_t α_i` in the basis `F_t α_j`, `j ∈ I`. If `t_y = t`, then `d_y` is a vector of this basis, and the coefficient is `δ`. The roots of the times `t, …, t + h - 1` are the roots that are nonnegative in this basis (see `root_clock`). This is the first rule. For the third rule let `y = (s, j)` and use `⟨y|x⟩ = -⟨d_x, γ l_y⟩` (`pair_gamma`). Here `γ l_y = F_(s+2) ω_j = F_(s+1) ω_j`, as `c_(s+1)` fixes `ω_j`. So `⟨y|x⟩` is the negative of the coefficient of `d_x` at `F_(s+1) α_j` in the basis of the time `s + 1`. For `s + 1 ≤ t_x ≤ s + h` this coefficient is `≥ 0`. For `t_x = s + h + 1` the root `-d_x` is a vector `F_(s+1) α_k` with `k ∈ I_(s+1)`, so `k ≠ j` and the coefficient is `0`. For the fourth rule pass from `x` to `x[-1]`, `h` times before `x`: `l` changes its sign, and the third rule applies.

AI reader verdict: SAME as the paragraph before (F1) in Appendix A: The four ranges and signs agree term by term, with the last range from h+1 to 2h+1; <y|x> = <d_y, l_x> in both. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "For places [CahillFan, Lemma 2.1 and Section 11.1] ⟨y|x⟩ ≥ 0 if 0 ≤ t_y - t_x ≤ h - 1, ⟨y|x⟩ = δ_xy if t_x = t_y, ⟨y|x⟩ ≤ 0 if 1 ≤ t_x - t_y ≤ h + 1, ⟨y|x⟩ ≥ 0 if h + 1 ≤ t_x - t_y ≤ 2h + 1".
Lean: the four rules in this order, for all places `x` and `y`. No difference. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem sign_rules (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (x y : ℤ × B) (hx : IsPl χ x) (hy : IsPl χ y) :
    (0 ≤ y.1 - x.1 → y.1 - x.1 ≤ χ.order - 1 → 0 ≤ bk χ y x) ∧
    (x.1 = y.1 → bk χ y x = if x = y then 1 else 0) ∧
    (1 ≤ x.1 - y.1 → x.1 - y.1 ≤ χ.order + 1 → bk χ y x ≤ 0) ∧
    (χ.order + 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ 2 * χ.order + 1 → 0 ≤ bk χ y x) := by
  refine ⟨fun h0 h1 => ?_, fun h => ?_, fun h0 h1 => bk_np hM χ hy hx h0 h1, fun h0 h1 => ?_⟩
  · have h := FANPLACE.n1 cs χ hM (VIII11J.om_fw (cs := cs)) (x := y) (y := x) hy hx h0 h1
    rwa [VIII11J.dd_dv, VIII11J.ll_lv] at h
  · rw [e1 hM χ h]; by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right fun h => e h.symm]
  · obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
    rw [VIII11J.lon_Fw hM χ] at hst
    exact bk_nn hM χ hst hy hx h0 h1

/-- THE PAIRING WITH `γ l`: `⟨d_x, γ l_y⟩ = -⟨y|x⟩`.

Source: the same paper, Appendix A, the sentence that ends the display (eq:signs).

Hand proof. `d_z = (1 - γ) l_z` for each place `z`. So `⟨d_x, γ l_y⟩ = ⟨l_x, γ l_y⟩ - ⟨γ l_x, γ l_y⟩ = ⟨l_x, γ l_y⟩ - ⟨l_x, l_y⟩ = -⟨l_x, d_y⟩ = -⟨y|x⟩`.

AI reader verdict: SAME as the paragraph before (F1) in Appendix A: Same identity for all places x, y; gamma = c_0 c_1 is prod false * prod true. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "and ⟨d_x, γ l_y⟩ = -⟨y|x⟩".
Lean: the same equation for all places `x` and `y`. No difference. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem pair_gamma (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (x y : ℤ × B) (hx : IsPl χ x) (hy : IsPl χ y) :
    ip M (dv χ x) (ρ cs (χ.prod false * χ.prod true) (lv χ y)) = -bk χ y x := e3 hM χ hy hx

/-- COMPATIBILITY BY ONE CHOICE OF LIFTS. `a` and `b` are places, `m ≥ 1`.

Source: the same paper, Appendix A, the sentence after (eq:signs); the definition of "compatible" is in the subsection on cluster parking functions.

Hand proof. Shift `a` by a multiple of `D` into the window `[t_b, t_b + D - 1]`: this gives lifts with `0 ≤ t_x - t_y ≤ D - 1`. Let `x, y` and `x' = sh^j x, y' = sh^k y` be two such choices. The two differences are in `[0, D - 1]` and differ by `(j - k) D`, so `j = k`. As `⟨sh y|sh x⟩ = ⟨y|x⟩`, the two brackets are equal. The symmetry in `a` and `b`: let the bracket vanish for lifts `x` of `a`, `y` of `b` with `0 ≤ t_x - t_y ≤ D - 1`, and let now `0 ≤ t_y - t_x ≤ D - 1`. If the times are equal, both brackets are `δ`. If `t_y > t_x`, then `1 ≤ t_(sh x) - t_y ≤ D - 1`, so `⟨x|y⟩ = ±⟨y|sh x⟩ = 0`.

AI reader verdict: SAME as the paragraph before (F1) in Appendix A: One pair of lifts in the range decides; adds that such a pair exists and symmetry, for m >= 1. Hypothesis hst fixes st as i -> i* through F_h = w_0, a fact of the setting that `compat_iff` does not prove. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "Two different m-labels are compatible if and only if ⟨y|x⟩ = 0 for lifts with 0 ≤ t_x - t_y ≤ D - 1."
Lean: `Cp χ st m a b` is compatibility of the labels of `a` and `b` (the bracket is `0` for ALL lifts `x` of `a`, `y` of `b` in the range). Three clauses: lifts in the range exist; for EACH ONE choice `x`, `y` in the range, compatible `↔ ⟨y|x⟩ = 0`; the relation is symmetric, so either label may give `x`. Differences: the labels need not be different (stronger; for one label both sides are false). `D = Lp χ m = mh + 2`, `st` is `i ↦ i*` (hypothesis `hst`: `w_0 α_i = -α_(i*)`), `SL χ st m a x` says that `x` is a lift of the label of `a`. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem compat_iff (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (a b : ℤ × B) (ha : IsPl χ a) (hb : IsPl χ b) :
    (∃ x y, SL χ st m a x ∧ SL χ st m b y ∧ 0 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ Lp χ m - 1) ∧
    (∀ x y, SL χ st m a x → SL χ st m b y → 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ Lp χ m - 1 → (Cp χ st m a b ↔ bk χ y x = 0)) ∧
    (Cp χ st m a b ↔ Cp χ st m b a) := by
  refine ⟨?_, fun x y hx hy h0 h1 => ⟨fun h => h x y hx hy h0 h1, fun h x' y' hx' hy' h0' h1' => ?_⟩, Cp_symm hM χ hm hst ha hb, Cp_symm hM χ hm hst hb ha⟩
  · obtain ⟨k, h1, h2⟩ := win_ex hM χ (m := m) (st := st) b.1 a
    exact ⟨_, b, ⟨k, rfl⟩, SL_refl χ b, by omega, by omega⟩
  · obtain ⟨j, rfl⟩ := SL_trans hM χ hst (SL_symm hM χ hst hx) hx'
    obtain ⟨k, rfl⟩ := SL_trans hM χ hst (SL_symm hM χ hst hy) hy'
    have hL := L_pos hM χ (m := m)
    rw [sh_fst', sh_fst'] at h0' h1'
    have e1 : j - k < 1 := by by_contra hc; push Not at hc; nlinarith
    have e2 : -1 < j - k := by by_contra hc; push Not at hc; nlinarith
    obtain rfl : j = k := by omega
    rw [bk_sh hM χ hm hst, h]

/-- INDEPENDENCE IN A WINDOW: for an `m`-cluster `C` and each `s`, the roots `d_a` of the lifts `a` with `s ≤ t_a ≤ s + D - 1` are linearly independent, and so are the `l_a`.

Source: the same paper, Appendix A, the paragraph before F1.

Hand proof. For two different lifts `a`, `z` in the window with `t_z ≤ t_a` we have `⟨z|a⟩ = 0`, and `⟨a|a⟩ = 1`. Let `∑ g_z d_z = 0` with a coefficient `≠ 0`, and take `a` of greatest time with `g_a ≠ 0`. Pair with `l_a`: all other terms vanish, so `g_a = 0`, a contradiction. If `∑ g_z l_z = 0`, apply `1 - γ` and use `d_z = (1 - γ) l_z`.

AI reader verdict: STRONGER than the paragraph before (F1) in Appendix A: Gives both independence claims for every window; also allows m = 0 and any index map st, so the paper's case st = * is included without a hypothesis on st. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "The roots d_a of the lifts a of an m-cluster in a window of D consecutive times are independent, and so are the l_a."
Lean: the two families over the lifts in the window `[s, s + D - 1]`, for every `s`. No difference. `IsCl χ st m C` says that `C` is an `m`-cluster, given as the set of all its lifts; `D = Lp χ m = mh + 2`. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem window_independent (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (st : B → B)
    (C : Set (ℤ × B)) (hC : IsCl χ st m C) (s : ℤ) :
    LinearIndependent ℝ (fun a : {a : ℤ × B // a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + Lp χ m - 1} => dv χ a.1) ∧
    LinearIndependent ℝ (fun a : {a : ℤ × B // a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + Lp χ m - 1} => lv χ a.1) := by
  have h := Wn_Cmp hM χ hC.prop s
  let f : {a : ℤ × B // a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + Lp χ m - 1} → {a // a ∈ Wn χ m C s} := fun a => ⟨a.1, (mem_Wn χ).2 a.2⟩
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg (fun z => z.1) e)
  exact ⟨(d_li hM χ h).comp f hf, (l_li hM χ h).comp f hf⟩

/-- THE ROOT CLOCK: among `2h` consecutive times each root is `d_x` for exactly one place `x`.

Source: the same paper, Appendix A, the paragraph before F1.

Hand proof. By the reduced word `c_0 c_1 c_0 ⋯` (`h` blocks) of the longest element, the roots of the `h` times from `s` are exactly the roots that are positive in the basis of the time `s`. The roots of the next `h` times are their negatives. So each root occurs. A root that occurs at two times less than `2h` apart would be positive and negative in one basis, so the times agree; at one time different indices give different basis vectors.

AI reader verdict: SAME as the paragraph before (F1) in Appendix A: Exactly one place in each window s..s+2h-1, for every integer s; also says that each d_x is a root. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "Among 2h consecutive times each root is d_x for exactly one place x."
Lean: for every `s` and every root `β` there is exactly one place `x` with `s ≤ t_x ≤ s + 2h - 1` and `d_x = β`; also each `d_x` is a root (more than the print). `roots cs` is the set of the `w α_i`, all of square length 2. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem root_clock (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (s : ℤ) :
    (∀ x, IsPl χ x → dv χ x ∈ roots cs) ∧
    ∀ β ∈ roots cs, ∃! x : ℤ × B, IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + 2 * χ.order - 1 ∧ dv χ x = β := by
  refine ⟨fun x _ => dv_root cs χ x, fun β hβ => ?_⟩
  have ex : ∃ x : ℤ × B, IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + 2 * χ.order - 1 ∧ dv χ x = β := by
    have key : ∀ v : B →₀ ℝ, v ∈ HXT190.posSys cs χ s ∨ -v ∈ HXT190.posSys cs χ s → v ∈ roots cs → ∃ x, IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + 2 * χ.order - 1 ∧ ρ cs (χ.prod false) (dv χ x) = v := by
      rintro v (h | h) _
      · obtain ⟨x, h1, h2, h3, h4⟩ := (mem_pos_of cs χ hM v).1 h
        exact ⟨x, h1, h2, by omega, h4⟩
      · obtain ⟨x, h1, h2, h3, h4⟩ := (mem_pos_of cs χ hM _).1 h
        have h5 := (HXT190.frameB_add_order cs χ (F84.Plugs.hST cs hM χ) x.1 v).2 ((mem_frame cs χ).2 ⟨x, h1, rfl, h4⟩)
        obtain ⟨y, g1, g2, g3⟩ := (mem_frame cs χ).1 h5
        exact ⟨y, g1, by omega, by omega, g3⟩
    have hr := c0_mem cs hβ (χ.prod false)
    obtain ⟨x, h1, h2, h3, h4⟩ := key _ (by
      rw [HXT190.mem_posSys_inv, HXT190.mem_posSys_inv, map_neg]
      have h6 := c0_mem cs hr (HXT190.gT χ s)⁻¹
      rcases (F26.Glue.root_nonneg_or_nonpos cs _ h6).1 with h | h
      · exact Or.inl ⟨h6, h⟩
      · exact Or.inr ⟨(F26.Glue.neg_mem_roots_iff cs _).2 h6, fun i => by have := h i; simpa using this⟩) hr
    refine ⟨x, h1, h2, h3, ?_⟩
    rw [← c0_c0 cs χ (dv χ x), h4, c0_c0]
  obtain ⟨x, h1, h2, h3, h4⟩ := ex
  exact ⟨x, ⟨h1, h2, h3, h4⟩, fun y ⟨g1, g2, g3, g4⟩ => dv_inj cs χ hM g1 h1 (g4.trans h4.symm) (by omega) (by omega)⟩

/-- THE POSITIVE ROOTS ARE AT THE TIMES `0, …, h - 1`.

Source: the same paper, Appendix A, the paragraph before F1.

Hand proof. At the time `0` the basis `F_0 α_i` is the basis of the simple roots, as `F_0 = 1`. So the first half of the proof of `root_clock` at `s = 0` gives the positive roots, each once.

AI reader verdict: SAME as the paragraph before (F1) in Appendix A: x -> d_x is a bijection from the places of these times onto the positive roots; 'once' follows in the paper from the sentence before. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "The times 0, …, h - 1 give the positive roots".
Lean: `x ↦ d_x` is a bijection from the places with `0 ≤ t_x ≤ h - 1` onto the set of the positive roots. Stronger than the print only in that each occurs once, which is the sentence before. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem positive_times (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    Set.BijOn (dv χ) {x | IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order - 1} (positiveRoots cs) := by
  have key : ∀ v, v ∈ positiveRoots cs ↔ ρ cs (χ.prod false) v ∈ HXT190.posSys cs χ 0 := fun v => by
    rw [HXT190.mem_posSys_inv, gT_zero cs, rho_inv]
  refine ⟨fun x hx => ?_, fun x hx y hy h => dv_inj cs χ hM hx.1 hy.1 h (by have := hx.2; have := hy.2; omega) (by have := hx.2; have := hy.2; omega), fun v hv => ?_⟩
  · exact (key _).2 ((mem_pos_of cs χ hM _).2 ⟨x, hx.1, hx.2.1, by have := hx.2.2; omega, rfl⟩)
  · obtain ⟨x, h1, h2, h3, h4⟩ := (mem_pos_of cs χ hM _).1 ((key v).1 hv)
    exact ⟨x, ⟨h1, h2, by omega⟩, by rw [← c0_c0 cs χ (dv χ x), h4, c0_c0]⟩

/-- FOR `1 ≤ t ≤ h` THE ROOTS `c_0 d_x` RUN THROUGH THE POSITIVE ROOTS ONCE.

Source: the same paper, Appendix A, the last sentence before F1.

Hand proof. At the time `1` the basis `c_0 F_1 α_i` is the basis of the simple roots, as `F_1 = c_0` and `c_0² = 1`. Apply `c_0` to the first half of the proof of `root_clock` at `s = 1`.

AI reader verdict: SAME as the paragraph before (F1) in Appendix A: x -> c_0 d_x is a bijection from the places of these times onto the positive roots; c_0 is prod false. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "and for 1 ≤ t ≤ h the roots c_0 d_x with t_x = t run through the positive roots once."
Lean: `x ↦ c_0 d_x` is a bijection from the places with `1 ≤ t_x ≤ h` onto the set of the positive roots. No difference. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`. -/
theorem positive_times_shifted (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    Set.BijOn (fun x => ρ cs (χ.prod false) (dv χ x)) {x | IsPl χ x ∧ 1 ≤ x.1 ∧ x.1 ≤ χ.order} (positiveRoots cs) := by
  have key : ∀ v, v ∈ positiveRoots cs ↔ v ∈ HXT190.posSys cs χ 1 := fun v => by
    rw [HXT190.mem_posSys_inv, gT_one, inv_one, rho_one]
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun v hv => ?_⟩
  · exact (key _).2 ((mem_pos_of cs χ hM _).2 ⟨x, hx.1, hx.2.1, by have := hx.2.2; omega, rfl⟩)
  · have h' : dv χ x = dv χ y := by
      have := congrArg (ρ cs (χ.prod false)) h
      dsimp only at this
      rwa [c0_c0, c0_c0] at this
    exact dv_inj cs χ hM hx.1 hy.1 h' (by have := hx.2; have := hy.2; omega) (by have := hx.2; have := hy.2; omega)
  · obtain ⟨x, h1, h2, h3, h4⟩ := (mem_pos_of cs χ hM _).1 ((key v).1 hv)
    exact ⟨x, ⟨h1, h2, by omega⟩, h4⟩

end FanSigns

end PLZ5
