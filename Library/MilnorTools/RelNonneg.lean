/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CpnNotin
public import Library.MilnorTools.VecAgree

@[expose] public section

/-!
# The coefficients of the exchange relations, and the colours of pairs of labels

Setting. `W` is finite, irreducible and simply laced. A place `x` has a time `t_x`, a root `d_x` and a weight `l_x`; `h` is the Coxeter number and `L = mh + 2` the period. If one label is removed from a cluster of level `m`, its complements form a sequence `e_0, e_1, …` with `e_(j+m+1)` the next lift of `e_j`, and `l_(e_j) + l_(e_(j+1)) = ∑ κ_x l_x` over places `x` between them.

HAND PROOF.
1. (`rel_nonneg`) `κ_x ≥ 0`, by the sign theorem for flips.
2. (`coef01`) Pair the relation with `d_x`. The pairings `⟨d_x | l_y⟩` are `0` for later compatible `y`, so `κ_x = ⟨x | e_j⟩ - ∑ κ_y ⟨x | y⟩` over the earlier `y`. All brackets are integers (`bk_int`), so all `κ_x` are integers, by induction on the time. The brackets are `≥ 0` in this range (`bk_pos`), so `κ_x ≤ ⟨x | e_j⟩ = (d_x, d_(e_j))`. The two roots have square length 2 and are different, so this product is smaller than 2. So `κ_x` is `0` or `1`. This is `COEF`.
3. (`alt_sum`, `kex`) The alternating sum of the relations number `0, …, m` gives `l_a + (-1)^m l_(a')`, `a = e_0`, `a'` its next lift, as a sum `∑ k_x l_x` with `k_x = (-1)^j` if `x` is in the relation number `j`, and `k_x = 0` if it is in none. The intervals of the relations are disjoint, so at most one `j` occurs. So `k_x` gives the colour `q(x; a) = j + 1`, or `0`, up to parity. The time of `e_j` is between `(j-1)h + 2` and `jh` after `a` (`lst_time`), which fixes `j` up to 1.
4. (`ksymm`) The coefficients of `a` and `x` for each other are equal up to the sign `(-1)^m`. Both sides are computed from the matrix of the brackets `⟨y | z⟩` of the places between `x` and `a'`, which is triangular: one coefficient is read from the left, the other from the right.
5. (`pair_pf`, `sumn_pf`) By step 4, `q(x; a) = 0` if and only if `q(a; x) = 0`. If not, `q(x; a) + q(a; x)` has the parity of `m`, and the bounds on the times leave only the value `m + 2`. The same argument shows that the colour is unique. This is `SUMN`.
6. (`times_pf`) The bounds of step 3 and the parity give the colour from the difference of the times. This is `TIMES`.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace OBCOL

open F1 F16 F18 F74 CLJUMP FUSSPL VIII11M

section Stmt

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def COEF (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ N e, FMSH.IsRd χ st m N → FMSH.Lst χ st m N e → ∀ (k : ℤ) (κ : (ℤ × B) →₀ ℝ), FMSH.Rel χ N (e k) (e (k + 1)) κ → ∀ x, κ x = 0 ∨ κ x = 1

/-- **The colour** `q(x; a) = q` of the label of `x` to the label of `a`, for `a`, `x` in the `m`-cluster `C`: with the complements `a = e_0, e_1, …` of `C - a` it is `j + 1` if a lift of `x` is in the
relation of `e_j`, `e_(j+1)`, `0 ≤ j ≤ m`; it is `0` if no lift of `x` is in one of these `m + 1` relations. -/
def Col (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (x a : ℤ × B) (q : ℕ) : Prop :=
  ∃ e : ℤ → ℤ × B, FMSH.Lst χ st m (FIVEFLIPS.Rem χ st m C a) e ∧ e 0 = a ∧
    ((∃ (j : ℕ) (κ : (ℤ × B) →₀ ℝ) (x' : ℤ × B), j ≤ m ∧ q = j + 1 ∧ FMSH.Rel χ (FIVEFLIPS.Rem χ st m C a) (e j) (e (j + 1)) κ ∧ SL χ st m x x' ∧ κ x' ≠ 0) ∨
      (q = 0 ∧ ∀ (j : ℕ) (κ : (ℤ × B) →₀ ℝ) (x' : ℤ × B), j ≤ m → FMSH.Rel χ (FIVEFLIPS.Rem χ st m C a) (e j) (e (j + 1)) κ → SL χ st m x x' → κ x' = 0))

def SUMN (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ C, IsCl χ st m C → ∀ a ∈ C, ∀ x ∈ C, ¬ SL χ st m a x → (∃! q, Col χ st m C x a q) ∧
    ∀ q q', Col χ st m C x a q → Col χ st m C a x q' → (q = 0 ∧ q' = 0) ∨ (q ≠ 0 ∧ q' ≠ 0 ∧ q + q' = m + 2)

def TIMES (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ C, IsCl χ st m C → ∀ a ∈ C, ∀ x ∈ C, ¬ SL χ st m a x → ∀ q, Col χ st m C x a q → q ≠ 0 → 0 < x.1 - a.1 → x.1 - a.1 < Lp χ m →
    ∀ u r : ℤ, 0 ≤ r → r < χ.order → x.1 - a.1 = u * χ.order + r → ((q : ℤ) = u + 1 ∨ (q : ℤ) = u + 2) ∧ (r ≤ 2 → (q : ℤ) = u + 1)

end Stmt

def UNIT_COLOUR : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      COEF χ st m ∧ SUMN χ st m ∧ TIMES χ st m

end OBCOL

namespace OBCOL

open F1 F16 F18 F74 CLJUMP FUSSPL VIII11M

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

theorem ss_int (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (i j : B) : ∃ n : ℤ, ip M (simpleRoot i) (simpleRoot j) = n := by
  by_cases h : i = j
  · subst h; exact ⟨2, by rw [ip_gf, F16.Glue.geometricForm_simpleRoot_self]; norm_num⟩
  · rw [ip_gf, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    rcases hB i j h with h1 | h1
    · refine ⟨0, ?_⟩; rw [h1]; norm_num
    · refine ⟨-1, ?_⟩; rw [h1]; norm_num

theorem sr_int (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (i : B) (v : V) (hv : ∀ k, ∃ n : ℤ, v k = n) : ∃ n : ℤ, ip M (simpleRoot i) v = n := by
  have h : ip M (simpleRoot i) v = ∑ k ∈ v.support, v k * ip M (simpleRoot i) (simpleRoot k) := by
    conv_lhs => rw [← Finsupp.sum_single v]
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_eq_mul, ← map_smul]; congr 1; unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h]
  choose a ha using hv
  choose b hb using fun k => ss_int (M := M) hB i k
  exact ⟨∑ k ∈ v.support, a k * b k, by push_cast; exact Finset.sum_congr rfl fun k _ => by rw [ha, hb]⟩

theorem rho_int (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (w : W) : ∀ v : V, (∀ k, ∃ n : ℤ, v k = n) → ∀ k, ∃ n : ℤ, ρ cs w v k = n := by
  induction w using cs.simple_induction with
  | simple i =>
    intro v hv k
    obtain ⟨a, ha⟩ := sr_int hB i v hv
    obtain ⟨b, hb⟩ := hv k
    rw [rho_simple, ha, Finsupp.sub_apply, Finsupp.smul_apply, hb]
    by_cases h : i = k
    · subst h; exact ⟨b - a, by unfold simpleRoot; rw [Finsupp.single_eq_same]; push_cast; simp⟩
    · exact ⟨b, by unfold simpleRoot; rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp⟩
  | one => intro v hv k; rw [rho_one]; exact hv k
  | mul a b iha ihb => intro v hv k; rw [rho_mul]; exact iha _ (ihb v hv) k

include cs in
theorem ip_fund (v : V) (i : B) : ip M v (TWM.fundW M i) = v i := by
  have h := HXE1Aux.weight_pair cs i v
  unfold E1.formP at h
  rw [ip_gf, F16.Glue.geometricForm_comm]
  linarith

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

theorem bk_int (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (x y : ℤ × B) : ∃ n : ℤ, bk χ x y = n := by
  have h : bk χ x y = ρ cs ((Fw χ y.1)⁻¹ * Fw χ x.1) (simpleRoot x.2) y.2 := by
    rw [← ip_fund (cs := cs), ← ip_rho cs (Fw χ y.1), ← rho_mul, mul_inv_cancel_left]; rfl
  rw [h]
  refine rho_int hB _ _ (fun k => ?_) _
  by_cases h : x.2 = k
  · exact ⟨1, by rw [← h]; unfold simpleRoot; rw [Finsupp.single_eq_same]; simp⟩
  · exact ⟨0, by unfold simpleRoot; rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp⟩

include hM in
theorem dd_bk {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) : ip M (dv χ x) (dv χ y) = bk χ x y + bk χ y x := by
  rw [dl hM χ hy, map_sub, e3 hM χ hy hx]; unfold bk; ring

include hM in
theorem bk_self (x : ℤ × B) : bk χ x x = 1 := (e1 hM χ rfl).trans (if_pos rfl)

include hM in
theorem bk_pos {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ χ.order - 1) : 0 ≤ bk χ x y := by
  have h := FANPLACE.n1 cs χ hM (VIII11J.om_fw (cs := cs)) (x := x) (y := y) hx hy h0 h1
  rwa [VIII11J.dd_dv, VIII11J.ll_lv] at h

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N : Set (ℤ × B)}

/-- the relation for the vectors `d` -/
theorem rel_d (hM : IsIrreducible M) {P : Set (ℤ × B)} (hP : ∀ x ∈ P, IsPl χ x) {b b' : ℤ × B} (hb : IsPl χ b) (hb' : IsPl χ b') {c : ℝ} {κ : (ℤ × B) →₀ ℝ} (hs : ∀ e ∈ κ.support, e ∈ P)
    (h : lv χ b + c • lv χ b' = κ.sum fun e r => r • lv χ e) : dv χ b + c • dv χ b' = κ.sum fun e r => r • dv χ e := by
  have h1 : (κ.sum fun e r => r • dv χ e) = (κ.sum fun e r => r • lv χ e) - ρ cs gg (κ.sum fun e r => r • lv χ e) := by
    unfold Finsupp.sum
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e he => by rw [map_smul, ← smul_sub, ← dl hM χ (hP e (hs e he))]
  rw [h1, ← h, map_add, map_smul, dl hM χ hb, dl hM χ hb', smul_sub]; abel

theorem ip_sumd (κ : (ℤ × B) →₀ ℝ) (v : V) : ip M (κ.sum fun e r => r • dv χ e) v = ∑ e ∈ κ.support, κ e * ip M (dv χ e) v := by
  unfold Finsupp.sum; rw [map_sum, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun e _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem ip_suml (κ : (ℤ × B) →₀ ℝ) (v : V) : ip M v (κ.sum fun e r => r • lv χ e) = ∑ e ∈ κ.support, κ e * ip M v (lv χ e) := by
  unfold Finsupp.sum; rw [map_sum]; exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul]

include hM hst in
theorem rel_nonneg (hm2 : 2 ≤ m) (hN : FMSH.IsRd χ st m N) {b b' : ℤ × B} (hb : FMSH.Cpn χ st m N b) (hb' : FMSH.Cpn χ st m N b') (lo : b.1 + 2 ≤ b'.1) (hi : b'.1 ≤ b.1 + χ.order)
    (hE : bk χ b b' = -1) {κ : (ℤ × B) →₀ ℝ} (h : FMSH.Rel χ N b b' κ) : ∀ x, 0 ≤ κ x := by
  have hm : 1 ≤ m := by omega
  have eR : FIVEFLIPS.Rem χ st m (FMSH.ad χ st m N b) b = N := by
    ext x
    refine ⟨fun hx => hx.1.resolve_right hx.2, fun hx => ⟨Or.inl hx, fun h1 => FMSH.not_SL hM χ hm hst hN hb hx (SL_symm hM χ hst h1)⟩⟩
  have hd := rel_d χ hM hN.pc.pl hb.1 hb'.1 (c := 1) (fun e he => (h.1 e he).1) (by rw [one_smul]; exact h.2)
  rw [one_smul] at hd
  have hn : FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m (FMSH.ad χ st m N b) b) b b' 1 κ := by
    rw [eR]
    exact ⟨(FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 hb, (FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 hb', lo, hi, one_pos, h.1, by rw [one_smul, ← hd]; abel, by rw [hE]; norm_num⟩
  exact FIVEFLIPS.g_nonneg χ hM hm2 hst hb.2 (FMSH.ad_self χ b) hn

include hM hst in
theorem coef01 (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) (hN : FMSH.IsRd χ st m N) {b b' : ℤ × B} (hb : FMSH.Cpn χ st m N b) (hb' : FMSH.Cpn χ st m N b')
    (lo : b.1 + 2 ≤ b'.1) (hi : b'.1 ≤ b.1 + χ.order) (hE : bk χ b b' = -1) {κ : (ℤ × B) →₀ ℝ} (h : FMSH.Rel χ N b b' κ) : ∀ x, κ x = 0 ∨ κ x = 1 := by
  have hm : 1 ≤ m := by omega
  have hL := FMSH.LL_big hM χ hm
  have h0 := rel_nonneg hM χ hst hm2 hN hb hb' lo hi hE h
  have key : ∀ e ∈ κ.support, κ e = bk χ e b - ∑ f ∈ κ.support.filter (fun f => f.1 < e.1), κ f * bk χ e f := by
    intro e he
    obtain ⟨e1, e2, e3⟩ := h.1 e he
    have p := congrArg (ip M (dv χ e)) h.2
    rw [map_add, ip_suml] at p
    have p2 : ip M (dv χ e) (lv χ b') = 0 := FMSH.zr2 hM χ hm hst hN hb' e1 (by omega) (by omega)
    have p3 : ∑ f ∈ κ.support, κ f * ip M (dv χ e) (lv χ f) = κ e + ∑ f ∈ κ.support.filter (fun f => f.1 < e.1), κ f * bk χ e f := by
      rw [← Finset.sum_filter_add_sum_filter_not κ.support (fun f => f.1 < e.1), add_comm]
      congr 1
      rw [Finset.sum_eq_single e]
      · rw [show ip M (dv χ e) (lv χ e) = 1 from bk_self hM χ e, mul_one]
      · intro f hf hne
        obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hf
        obtain ⟨f3, f4, f5⟩ := h.1 f f1
        rw [show ip M (dv χ e) (lv χ f) = 0 from FIVEFLIPS.cp0 hM χ hN.pc f3 e1 hne (by omega) (by omega), mul_zero]
      · intro hn; exact absurd (Finset.mem_filter.2 ⟨he, lt_irrefl _⟩) hn
    rw [p2, p3] at p
    have : bk χ e b = ip M (dv χ e) (lv χ b) := rfl
    linarith
  have hint : ∀ n : ℕ, ∀ e ∈ κ.support, (e.1 - b.1).toNat = n → ∃ z : ℤ, κ e = z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e he hn
      have h2 : ∀ f : ℤ × B, ∃ z : ℤ, f ∈ κ.support.filter (fun f => f.1 < e.1) → κ f * bk χ e f = z := by
        intro f
        by_cases hf : f ∈ κ.support.filter (fun f => f.1 < e.1)
        · obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hf
          have f3 := (h.1 f f1).2.1; have e3 := (h.1 e he).2.1
          obtain ⟨z, hz⟩ := ih _ (by omega) f f1 rfl
          obtain ⟨z', hz'⟩ := bk_int χ hB e f
          exact ⟨z * z', fun _ => by rw [hz, hz']; push_cast; rfl⟩
        · exact ⟨0, fun h => absurd h hf⟩
      choose z hz using h2
      obtain ⟨a, ha⟩ := bk_int χ hB e b
      exact ⟨a - ∑ f ∈ κ.support.filter (fun f => f.1 < e.1), z f, by rw [key e he, ha, Finset.sum_congr rfl hz]; push_cast; rfl⟩
  intro e
  by_cases he : e ∈ κ.support
  · obtain ⟨e1, e2, e3⟩ := h.1 e he
    have hle : κ e ≤ bk χ e b := by
      rw [key e he]
      have : 0 ≤ ∑ f ∈ κ.support.filter (fun f => f.1 < e.1), κ f * bk χ e f := by
        refine Finset.sum_nonneg fun f hf => ?_
        obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hf
        obtain ⟨f3, f4, f5⟩ := h.1 f f1
        exact mul_nonneg (h0 f) (bk_pos hM χ (hN.pc.pl e e1) (hN.pc.pl f f3) (by omega) (by omega))
      linarith
    have hbe : bk χ b e = 0 := FMSH.zr1 hM χ hm hst hN hb e1 (by omega) (by omega)
    have hdd : ip M (dv χ e) (dv χ b) = bk χ e b := by rw [dd_bk hM χ (hN.pc.pl e e1) hb.1, hbe, add_zero]
    have hne : dv χ e - dv χ b ≠ 0 := fun h1 => by
      have h2 := bk_self hM χ e
      unfold bk at h2 hbe
      rw [sub_eq_zero.1 h1, hbe] at h2; norm_num at h2
    have hp := ip_pos (cs := cs) hne
    have n1 : ip M (dv χ e) (dv χ e) = 2 := by have := FMSH.ip_dd (cs := cs) χ 1 e; rwa [rho_one] at this
    have n2 : ip M (dv χ b) (dv χ b) = 2 := by have := FMSH.ip_dd (cs := cs) χ 1 b; rwa [rho_one] at this
    simp only [map_sub, LinearMap.sub_apply] at hp
    rw [n1, n2, ip_symm (dv χ b) (dv χ e), hdd] at hp
    obtain ⟨z, hz⟩ := hint _ e he rfl
    have a1 := h0 e
    rw [hz] at hle a1 ⊢
    have a2 : (z : ℝ) < 2 := by linarith
    have a3 : 0 ≤ z := by exact_mod_cast a1
    have a4 : z < 2 := by exact_mod_cast a2
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · left; simp
    · right; simp
  · left; exact Finsupp.notMem_support_iff.1 he

include hM hst in
theorem coef_pf (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) : COEF χ st m := by
  intro N e hN he k κ h
  have hE : bk χ (e k) (e (k + 1)) = -1 := by have := he.val k 1 (by omega); rw [pow_one] at this; exact_mod_cast this
  exact coef01 hM χ hst hB hm2 hN (he.cp k) (he.cp (k + 1)) (he.lo k) (he.hi k) hE h

include hM in
theorem rel_uniq (hN : IsPC χ st m N) {b b' : ℤ × B} (h1 : b'.1 ≤ b.1 + LL) {κ κ' : (ℤ × B) →₀ ℝ} (h : FMSH.Rel χ N b b' κ) (h' : FMSH.Rel χ N b b' κ') : κ = κ' := by
  have s1 : ∀ {κ : (ℤ × B) →₀ ℝ}, FMSH.Rel χ N b b' κ → κ.support ⊆ Wn χ m N (b.1 + 1) := fun h e he => by
    obtain ⟨a1, a2, a3⟩ := h.1 e he; exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  have e1 := h.2.symm.trans h'.2
  rw [Finsupp.sum_of_support_subset _ (s1 h) _ (by simp), Finsupp.sum_of_support_subset _ (s1 h') _ (by simp)] at e1
  have h2 := l_zero hM χ (Wn_Cmp hM χ hN (b.1 + 1)) (fun e => κ e - κ' e) (by simp only [sub_smul, Finset.sum_sub_distrib, e1, sub_self])
  ext e
  by_cases he : e ∈ Wn χ m N (b.1 + 1)
  · exact sub_eq_zero.1 (h2 e he)
  · rw [Finsupp.notMem_support_iff.1 fun h3 => he (s1 h h3), Finsupp.notMem_support_iff.1 fun h3 => he (s1 h' h3)]

theorem step_le {e e' : ℤ → ℤ × B} (h : FMSH.Lst χ st m N e) (h' : FMSH.Lst χ st m N e') {k k' : ℤ} (hk : e k = e' k') : (e (k + 1)).1 ≤ (e' (k' + 1)).1 := by
  obtain ⟨j, hj⟩ := h.all _ (h'.cp (k' + 1))
  rw [hj]
  by_contra h1
  have h2 : j < k + 1 := by
    by_contra h3; have := FMSH.lst_mono χ h (not_lt.1 h3); omega
  have h3 := FMSH.lst_mono χ h (show j ≤ k by omega)
  have h4 := h'.lo k'
  rw [hj, ← hk] at h4; omega

theorem step_ge {e e' : ℤ → ℤ × B} (h : FMSH.Lst χ st m N e) (h' : FMSH.Lst χ st m N e') {k k' : ℤ} (hk : e k = e' k') : (e' (k' - 1)).1 ≤ (e (k - 1)).1 := by
  obtain ⟨j, hj⟩ := h.all _ (h'.cp (k' - 1))
  rw [hj]
  by_contra h1
  have h2 : k - 1 < j := by
    by_contra h3; have := FMSH.lst_mono χ h (not_lt.1 h3); omega
  have h3 := FMSH.lst_mono χ h (show k ≤ j by omega)
  have h4 := h'.lo (k' - 1)
  rw [sub_add_cancel, hj, ← hk] at h4; omega

include hM hst in
theorem lst_uniq (hm : 1 ≤ m) (hN : FMSH.IsRd χ st m N) {e e' : ℤ → ℤ × B} (h : FMSH.Lst χ st m N e) (h' : FMSH.Lst χ st m N e') (h0 : e 0 = e' 0) : e = e' := by
  funext k
  induction k using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact FMSH.cpn_time hM χ hm hst hN (h.cp _) (h'.cp _) (le_antisymm (step_le χ h h' ih) (step_le χ h' h ih.symm))
  | pred i ih => exact FMSH.cpn_time hM χ hm hst hN (h.cp _) (h'.cp _) (le_antisymm (step_ge χ h' h ih.symm) (step_ge χ h h' ih))

/-- the alternating sum of the first `n` relations -/
theorem alt_sum (f : ℕ → V) (r : ℕ → V) (h : ∀ j, f j + f (j + 1) = r j) (n : ℕ) : f 0 + (-1 : ℝ) ^ n • f (n + 1) = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j • r j := by
  induction n with
  | zero => simp [h]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, ← h (n + 1), pow_succ, smul_add]; module

include hM hst in
theorem lst_time {e : ℤ → ℤ × B} (h : FMSH.Lst χ st m N e) (j : ℕ) (hj : j ≤ m) : (e j).1 - (e 0).1 ≤ j * χ.order ∧ ((j : ℤ) - 1) * χ.order + 2 ≤ (e j).1 - (e 0).1 := by
  have h1 : ∀ i : ℕ, ∀ k : ℤ, (e (k + i)).1 - (e k).1 ≤ i * χ.order := by
    intro i k
    induction i with
    | zero => simp
    | succ i ih => have := h.hi (k + i); push_cast; rw [← add_assoc]; linarith
  refine ⟨by have := h1 j 0; rwa [zero_add] at this, ?_⟩
  have h2 := h1 (m + 1 - j) j
  have h3 := h.sh 0
  have h4 : (e (m + 1 : ℤ)).1 = (e 0).1 + LL := by rw [zero_add] at h3; rw [h3, sh_fst', one_mul]
  rw [show (j : ℤ) + ((m + 1 - j : ℕ) : ℤ) = m + 1 by omega, h4] at h2
  have h5 : LL = m * χ.order + 2 := rfl
  rw [show (((m + 1 - j : ℕ) : ℤ)) = m + 1 - j by omega, h5] at h2
  linarith

include hM hst in
/-- the coefficient function `k` of `l_a + (-1)^m l_(sh a)`, and the colours that it gives -/
theorem kex (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) {C : Set (ℤ × B)} (hC : IsCl χ st m C) {a : ℤ × B} (ha : a ∈ C) :
    ∃ k : (ℤ × B) →₀ ℝ, (∀ x ∈ k.support, x ∈ C ∧ a.1 < x.1 ∧ x.1 < a.1 + LL) ∧ lv χ a + (-1 : ℝ) ^ m • lv χ (shk χ st m 1 a) = (k.sum fun e r => r • lv χ e) ∧
      ∀ x ∈ C, a.1 < x.1 → x.1 < a.1 + LL → ∀ q, Col χ st m C x a q →
        (q = 0 ∧ k x = 0) ∨ ∃ j : ℕ, j ≤ m ∧ q = j + 1 ∧ k x = (-1) ^ j ∧ ((j : ℤ) - 1) * χ.order + 2 < x.1 - a.1 ∧ x.1 - a.1 < ((j : ℤ) + 1) * χ.order := by
  have hm : 1 ≤ m := by omega
  obtain ⟨hN, hca, -⟩ := FMSH.rd_of hM χ hm hst hC ha
  obtain ⟨e, he, e0⟩ := FMSH.lst_ex hM χ hst hm2 hN hca
  choose κ hκ using he.rel
  have hsh : e ((m : ℤ) + 1) = shk χ st m 1 a := by rw [← e0, ← he.sh, zero_add]
  have hTL : (e ((m : ℤ) + 1)).1 = a.1 + LL := by rw [hsh, sh_fst', one_mul]
  have rng : ∀ j : ℕ, j ≤ m → ∀ x, κ j x ≠ 0 → x ∈ C ∧ a.1 < x.1 ∧ x.1 < a.1 + LL ∧ (e j).1 < x.1 ∧ x.1 < (e (j + 1)).1 := by
    intro j hj x hx
    obtain ⟨h1, h2, h3⟩ := (hκ j).1 x (Finsupp.mem_support_iff.2 hx)
    have h4 := FMSH.lst_mono χ he (show (0 : ℤ) ≤ j by omega)
    have h5 := FMSH.lst_mono χ he (show (j : ℤ) + 1 ≤ m + 1 by omega)
    rw [e0] at h4; rw [hTL] at h5
    exact ⟨h1.1, by omega, by omega, h2, h3⟩
  have one : ∀ j j' : ℕ, j ≤ m → j' ≤ m → ∀ x, κ j x ≠ 0 → κ j' x ≠ 0 → j = j' := by
    intro j j' hj hj' x h1 h2
    obtain ⟨-, -, -, a1, a2⟩ := rng j hj x h1
    obtain ⟨-, -, -, b1, b2⟩ := rng j' hj' x h2
    rcases lt_trichotomy j j' with h | h | h
    · have := FMSH.lst_mono χ he (show (j : ℤ) + 1 ≤ j' by omega); omega
    · exact h
    · have := FMSH.lst_mono χ he (show (j' : ℤ) + 1 ≤ j by omega); omega
  have kval : ∀ x, (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j • κ j) x = ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * κ j x := fun x => by
    exact map_sum (Finsupp.applyAddHom x) _ _
  refine ⟨∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j • κ j, fun x hx => ?_, ?_, fun x hx h0 h1 q hq => ?_⟩
  · have h1 := Finsupp.mem_support_iff.1 hx
    rw [kval] at h1
    obtain ⟨j, hj, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨a1, a2, a3, -⟩ := rng j (by have := Finset.mem_range.1 hj; omega) x (right_ne_zero_of_mul h2)
    exact ⟨a1, a2, a3⟩
  · have h1 := alt_sum (fun j : ℕ => lv χ (e j)) (fun j : ℕ => (κ j).sum fun e r => r • lv χ e) (fun j => by push_cast; exact (hκ j).2) m
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h1
    rw [e0, hsh] at h1
    rw [h1, ← Finsupp.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Finsupp.linearCombination_apply]
  · obtain ⟨e', he', e0', hq⟩ := hq
    obtain rfl : e = e' := lst_uniq hM χ hst hm hN he he' (e0.trans e0'.symm)
    rcases hq with ⟨j, κ', x', hj, hq, hr, hs, hne⟩ | ⟨hq, hz⟩
    · obtain rfl : κ j = κ' := rel_uniq hM χ hN.pc (by have := he.hi j; have := FMSH.LL_big hM χ hm; omega) (hκ j) hr
      obtain ⟨a1, a2, a3, a4, a5⟩ := rng j hj x' hne
      obtain rfl : x = x' := SL_win hM χ hs (by omega) (by omega)
      right
      refine ⟨j, hj, hq, ?_, ?_⟩
      · have hE : bk χ (e j) (e (j + 1)) = -1 := by have := he.val j 1 (by omega); rw [pow_one] at this; exact_mod_cast this
        have h1 := (coef01 hM χ hst hB hm2 hN (he.cp j) (he.cp (j + 1)) (he.lo j) (he.hi j) hE (hκ j) x).resolve_left hne
        rw [kval, Finset.sum_eq_single j]
        · rw [h1, mul_one]
        · intro i hi hij
          by_contra h2
          exact hij (one i j (by have := Finset.mem_range.1 hi; omega) hj x (right_ne_zero_of_mul h2) hne)
        · intro h2; exact absurd (Finset.mem_range.2 (by omega)) h2
      · have t1 := lst_time hM χ hst he j hj
        have t2 := he.hi j
        rw [e0] at t1
        constructor
        · linarith [t1.2]
        · linarith [t1.1]
    · left
      refine ⟨hq, ?_⟩
      rw [kval]
      exact Finset.sum_eq_zero fun j hj => by rw [hz j (κ j) x (by have := Finset.mem_range.1 hj; omega) (hκ j) (SL_refl χ x), mul_zero]

include hM hst in
/-- **the symmetry of the alternating coefficients** -/
theorem ksymm (hm : 1 ≤ m) {C : Set (ℤ × B)} (hC : IsPC χ st m C) {a x : ℤ × B} (ha : a ∈ C) (hx : x ∈ C) (h0 : a.1 < x.1) (h1 : x.1 < a.1 + LL) {k k' : (ℤ × B) →₀ ℝ}
    (hk : ∀ y ∈ k.support, y ∈ C ∧ a.1 < y.1 ∧ y.1 < a.1 + LL) (hk2 : lv χ a + (-1 : ℝ) ^ m • lv χ (shk χ st m 1 a) = k.sum fun e r => r • lv χ e)
    (hk' : ∀ y ∈ k'.support, y ∈ C ∧ x.1 < y.1 ∧ y.1 < x.1 + LL) (hk2' : lv χ x + (-1 : ℝ) ^ m • lv χ (shk χ st m 1 x) = k'.sum fun e r => r • lv χ e) :
    k' (shk χ st m 1 a) = (-1) ^ m * k x := by
  have hL := FMSH.LL_big hM χ hm
  have hh := FMSH.ho2 hM χ
  have sgm : sg (m : ℤ) = (-1 : ℝ) ^ m := by
    unfold sg
    by_cases h : Even m
    · rw [if_pos (by exact_mod_cast h), h.neg_one_pow]
    · rw [if_neg (by exact_mod_cast h), (Nat.not_even_iff_odd.1 h).neg_one_pow]
  have sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← sgm]; exact sg_sq _
  set s : ℝ := (-1) ^ m with hs
  set a' := shk χ st m 1 a with ha'
  have ha'C : a' ∈ C := hC.sh a ha 1
  have ta' : a'.1 = a.1 + LL := by rw [ha', sh_fst', one_mul]
  have hd := rel_d χ hM hC.pl (hC.pl a ha) (hC.pl a' ha'C) (fun e he => (hk e he).1) hk2
  let I := (Wn χ m C x.1).filter fun f => f.1 ≤ a'.1
  have mI : ∀ f, f ∈ I ↔ f ∈ C ∧ x.1 ≤ f.1 ∧ f.1 ≤ a'.1 := fun f => by
    rw [Finset.mem_filter, mem_Wn]; constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
  have xI : x ∈ I := (mI x).2 ⟨hx, le_rfl, by omega⟩
  have aI : a' ∈ I := (mI a').2 ⟨ha'C, by omega, le_rfl⟩
  have xa : x ≠ a' := fun h => by rw [h] at h1; omega
  let v : ℤ × B → ℝ := fun f => if f = x then -1 else k' f
  let u : ℤ × B → ℝ := fun f => if f = a' then s else -k f
  have r1 : ∀ y ∈ I, ∑ f ∈ I, bk χ y f * v f = if y = x then -1 else 0 := by
    intro y hy
    obtain ⟨y1, y2, y3⟩ := (mI y).1 hy
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl, Finset.sum_eq_single y]
      · rw [bk_self hM χ]; simp [v]
      · intro f hf hne
        obtain ⟨f1, f2, f3⟩ := (mI f).1 hf
        rw [FIVEFLIPS.cp0 hM χ hC f1 y1 hne (by omega) (by omega), zero_mul]
      · exact fun h => absurd hy h
    · rw [if_neg hyx]
      have p := congrArg (ip M (dv χ y)) hk2'
      rw [map_add, map_smul, ip_suml, smul_eq_mul] at p
      have p2 : ip M (dv χ y) (lv χ (shk χ st m 1 x)) = 0 := by
        have := e4 hM χ hm hst (hC.pl y y1) (hC.pl x hx)
        rw [FIVEFLIPS.cp0 hM χ hC y1 hx hyx (by omega) (by omega), mul_zero, neg_zero] at this; exact this
      rw [p2, mul_zero, add_zero] at p
      have p3 : ∑ f ∈ k'.support, k' f * ip M (dv χ y) (lv χ f) = ∑ f ∈ I.erase x, bk χ y f * v f := by
        have q1 : ∑ f ∈ I.erase x, bk χ y f * v f = ∑ f ∈ I.erase x, k' f * bk χ y f := Finset.sum_congr rfl fun f hf => by
          simp only [v]; rw [if_neg (Finset.ne_of_mem_erase hf), mul_comm]
        rw [q1]
        rw [← Finset.sum_subset (Finset.inter_subset_left : k'.support ∩ I.erase x ⊆ k'.support), ← Finset.sum_subset (Finset.inter_subset_right : k'.support ∩ I.erase x ⊆ I.erase x)]
        · rfl
        · intro f hf hn
          rw [Finsupp.notMem_support_iff.1 fun h => hn (Finset.mem_inter.2 ⟨h, hf⟩), zero_mul]
        · intro f hf hn
          obtain ⟨f1, f2, f3⟩ := hk' f hf
          have f4 : ¬ f.1 ≤ a'.1 := fun h => hn (Finset.mem_inter.2 ⟨hf, Finset.mem_erase.2 ⟨fun h => by rw [h] at f2; omega, (mI f).2 ⟨f1, by omega, h⟩⟩⟩)
          rw [show ip M (dv χ y) (lv χ f) = 0 from FIVEFLIPS.cp0 hM χ hC f1 y1 (fun h => by rw [h] at f4; omega) (by omega) (by omega), mul_zero]
      rw [← Finset.add_sum_erase I _ xI, ← p3, ← p]
      simp only [v, if_true]; unfold bk; ring
  have r2 : ∀ f ∈ I, ∑ y ∈ I, u y * bk χ y f = if f = a' then s else 0 := by
    intro f hf
    obtain ⟨f1, f2, f3⟩ := (mI f).1 hf
    by_cases hfa : f = a'
    · rw [if_pos hfa, Finset.sum_eq_single a']
      · rw [hfa, bk_self hM χ]; simp [u]
      · intro y hy hne
        obtain ⟨y1, y2, y3⟩ := (mI y).1 hy
        rw [hfa, FIVEFLIPS.cp0 hM χ hC ha'C y1 (Ne.symm hne) (by omega) (by omega), mul_zero]
      · exact fun h => absurd aI h
    · rw [if_neg hfa]
      have p := congrArg (fun w => ip M w (lv χ f)) hd
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at p
      rw [ip_sumd] at p
      have p2 : ip M (dv χ a) (lv χ f) = 0 := by
        have h2 := e4 hM χ hm hst (hC.pl a ha) (hC.pl _ (hC.sh f f1 (-1)))
        rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero'] at h2
        have t2 : (shk χ st m (-1) f).1 = f.1 - LL := by rw [sh_fst']; ring
        rw [FIVEFLIPS.cp0 hM χ hC ha (hC.sh f f1 (-1)) (fun h => hfa (by rw [ha', h, sh_sh' hM χ hst, add_neg_cancel, sh_zero'])) (by omega) (by omega), mul_zero, neg_zero] at h2
        exact h2
      rw [p2, zero_add] at p
      have p3 : ∑ y ∈ k.support, k y * ip M (dv χ y) (lv χ f) = -∑ y ∈ I.erase a', u y * bk χ y f := by
        have q1 : -∑ y ∈ I.erase a', u y * bk χ y f = ∑ y ∈ I.erase a', k y * bk χ y f := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun y hy => by simp only [u]; rw [if_neg (Finset.ne_of_mem_erase hy)]; ring
        rw [q1]
        rw [← Finset.sum_subset (Finset.inter_subset_left : k.support ∩ I.erase a' ⊆ k.support), ← Finset.sum_subset (Finset.inter_subset_right : k.support ∩ I.erase a' ⊆ I.erase a')]
        · rfl
        · intro y hy hn
          rw [Finsupp.notMem_support_iff.1 fun h => hn (Finset.mem_inter.2 ⟨h, hy⟩), zero_mul]
        · intro y hy hn
          obtain ⟨y1, y2, y3⟩ := hk y hy
          have y4 : ¬ x.1 ≤ y.1 := fun h => hn (Finset.mem_inter.2 ⟨hy, Finset.mem_erase.2 ⟨fun h => by rw [h] at y3; omega, (mI y).2 ⟨y1, h, by omega⟩⟩⟩)
          rw [show ip M (dv χ y) (lv χ f) = 0 from FIVEFLIPS.cp0 hM χ hC f1 y1 (fun h => by rw [h] at f2; omega) (by omega) (by omega), mul_zero]
      rw [← Finset.add_sum_erase I _ aI]
      rw [p3] at p
      have : u a' = s := by simp [u]
      rw [this]; unfold bk at p ⊢; linarith
  have d1 : ∑ y ∈ I, u y * ∑ f ∈ I, bk χ y f * v f = -u x := by
    rw [Finset.sum_congr rfl fun y hy => by rw [r1 y hy], Finset.sum_eq_single x (fun y _ h => by rw [if_neg h, mul_zero]) (fun h => absurd xI h), if_pos rfl]; ring
  have d2 : ∑ y ∈ I, u y * ∑ f ∈ I, bk χ y f * v f = s * v a' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ f ∈ I, ∑ y ∈ I, u y * (bk χ y f * v f) = (if f = a' then s else 0) * v f := fun f hf => by
      rw [← r2 f hf, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_eq_single a' (fun y _ h => by rw [if_neg h, zero_mul]) (fun h => absurd aI h), if_pos rfl]
  have d3 := d1.symm.trans d2
  simp only [u, v] at d3
  rw [if_neg xa, if_neg (Ne.symm xa), neg_neg] at d3
  rw [d3, ← mul_assoc, sq, one_mul]

include hM hst in
theorem col_lift {C : Set (ℤ × B)} {x x₀ a : ℤ × B} (h : SL χ st m x x₀) {q : ℕ} (hq : Col χ st m C x a q) : Col χ st m C x₀ a q := by
  obtain ⟨e, he, e0, hq⟩ := hq
  refine ⟨e, he, e0, hq.imp ?_ ?_⟩
  · rintro ⟨j, κ, x', h1, h2, h3, h4, h5⟩; exact ⟨j, κ, x', h1, h2, h3, SL_trans hM χ hst (SL_symm hM χ hst h) h4, h5⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j κ x' h3 h4 h5 => h2 j κ x' h3 h4 (SL_trans hM χ hst h h5)⟩

include hM hst in
/-- the relation of the shifted pair -/
theorem rel_sh (hm : 1 ≤ m) (hN : IsPC χ st m N) {b b' : ℤ × B} {κ : (ℤ × B) →₀ ℝ} (h : FMSH.Rel χ N b b' κ) (i : ℤ) :
    ∃ κ', FMSH.Rel χ N (shk χ st m i b) (shk χ st m i b') κ' ∧ ∀ x, κ' (shk χ st m i x) = κ x := by
  have inj : Function.Injective (shk χ st m i) := fun x y h => by
    have := congrArg (shk χ st m (-i)) h
    rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this
  refine ⟨κ.embDomain ⟨_, inj⟩, ⟨?_, ?_⟩, fun x => Finsupp.embDomain_apply_self ⟨_, inj⟩ κ x⟩
  · intro e he
    rw [Finsupp.support_embDomain, Finset.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := h.1 x hx
    refine ⟨hN.sh x h1 i, ?_, ?_⟩
    · change (shk χ st m i b).1 < (shk χ st m i x).1; rw [sh_fst', sh_fst']; omega
    · change (shk χ st m i x).1 < (shk χ st m i b').1; rw [sh_fst', sh_fst']; omega
  · rw [Finsupp.sum_embDomain]
    change _ = κ.sum fun e r => r • lv χ (shk χ st m i e)
    simp only [lv_sh hM χ hm hst, sgv_sg]
    rw [← smul_add, ← map_add, h.2]
    unfold Finsupp.sum
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_comm]

include hM hst in
/-- the colour does not change if the lift of `a` changes -/
theorem col_base (hm : 1 ≤ m) {C : Set (ℤ × B)} (hC : IsPC χ st m C) {x a : ℤ × B} (i : ℤ) {q : ℕ} (hq : Col χ st m C x a q) : Col χ st m C x (shk χ st m i a) q := by
  have eR : FIVEFLIPS.Rem χ st m C (shk χ st m i a) = FIVEFLIPS.Rem χ st m C a := by
    ext y; exact and_congr_right fun _ => not_congr ⟨fun h => SL_trans hM χ hst ⟨i, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨i, rfl⟩) h⟩
  have hN := FIVEFLIPS.rem_pc hM χ hst hC a
  have shsh : ∀ (i : ℤ) y, shk χ st m (-i) (shk χ st m i y) = y := fun i y => by rw [sh_sh' hM χ hst, neg_add_cancel, sh_zero']
  obtain ⟨e, he, e0, hq⟩ := hq
  have hs : ∀ j, shk χ st m i (e j) = e (j + i * (m + 1)) := fun j => (FMSH.lst_shk hM χ hst he j i).symm
  have he' : FMSH.Lst χ st m (FIVEFLIPS.Rem χ st m C a) (fun j => e (j + i * (m + 1))) := by
    refine ⟨fun k => he.cp _, fun b hb => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k j hj => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := he.all b hb; exact ⟨k - i * (m + 1), by rw [hk]; congr 1; ring⟩
    · have := he.lo (k + i * (m + 1)); rwa [add_right_comm] at this
    · have := he.hi (k + i * (m + 1)); rwa [add_right_comm] at this
    · rw [show k + 2 + i * ((m : ℤ) + 1) = k + i * (m + 1) + 2 by ring]; exact he.two (k + i * (m + 1))
    · have := he.sh (k + i * (m + 1)); rwa [add_right_comm] at this
    · have := he.val (k + i * (m + 1)) j hj; rwa [add_right_comm] at this
    · have := he.rel (k + i * (m + 1)); rwa [add_right_comm] at this
  refine ⟨_, by rw [eR]; exact he', by rw [← hs, e0], ?_⟩
  rw [eR]
  simp only [← hs]
  refine hq.imp ?_ ?_
  · rintro ⟨j, κ, x', h1, h2, h3, h4, h5⟩
    obtain ⟨κ', k1, k2⟩ := rel_sh hM χ hst hm hN h3 i
    exact ⟨j, κ', shk χ st m i x', h1, h2, k1, SL_trans hM χ hst h4 ⟨i, rfl⟩, by rw [k2]; exact h5⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j κ x' h3 h4 h5 => ?_⟩
    obtain ⟨κ', k1, k2⟩ := rel_sh hM χ hst hm hN h4 (-i)
    rw [shsh, shsh] at k1
    rw [← k2]; exact h2 j κ' _ h3 k1 (SL_trans hM χ hst h5 ⟨-i, rfl⟩)

include hM hst in
theorem col_ex (hm2 : 2 ≤ m) {C : Set (ℤ × B)} (hC : IsCl χ st m C) {a : ℤ × B} (ha : a ∈ C) (x : ℤ × B) : ∃ q, Col χ st m C x a q := by
  obtain ⟨hN, hca, -⟩ := FMSH.rd_of hM χ (by omega) hst hC ha
  obtain ⟨e, he, e0⟩ := FMSH.lst_ex hM χ hst hm2 hN hca
  by_cases h : ∃ (j : ℕ) (κ : (ℤ × B) →₀ ℝ) (x' : ℤ × B), j ≤ m ∧ FMSH.Rel χ (FIVEFLIPS.Rem χ st m C a) (e j) (e (j + 1)) κ ∧ SL χ st m x x' ∧ κ x' ≠ 0
  · obtain ⟨j, κ, x', h1, h2, h3, h4⟩ := h
    exact ⟨j + 1, e, he, e0, Or.inl ⟨j, κ, x', h1, rfl, h2, h3, h4⟩⟩
  · push Not at h
    exact ⟨0, e, he, e0, Or.inr ⟨rfl, h⟩⟩

include hM hst in
/-- two labels with lifts at one time have the colour 0 -/
theorem col_same {C : Set (ℤ × B)} (hC : IsPC χ st m C) {a x : ℤ × B} (h : x.1 = a.1) {q : ℕ} (hq : Col χ st m C x a q) : q = 0 := by
  obtain ⟨e, he, e0, hq⟩ := hq
  rcases hq with ⟨j, κ, x', h1, h2, h3, h4, h5⟩ | h
  · obtain ⟨a1, a2, a3⟩ := h3.1 x' (Finsupp.mem_support_iff.2 h5)
    have b1 := FMSH.lst_mono χ he (show (0 : ℤ) ≤ j by omega)
    have b2 := FMSH.lst_mono χ he (show (j : ℤ) + 1 ≤ 0 + (m + 1) by omega)
    rw [he.sh 0, sh_fst', one_mul, e0] at b2
    rw [e0] at b1
    have := SL_win hM χ h4 (by omega) (by omega)
    rw [this] at h; omega
  · exact h.1

include hM hst in
/-- the case of a lift of `x` in the period after `a` -/
theorem pair_pf (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) {C : Set (ℤ × B)} (hC : IsCl χ st m C) {a x : ℤ × B} (ha : a ∈ C) (hx : x ∈ C) (h0 : a.1 < x.1) (h1 : x.1 < a.1 + LL) :
    (∀ q q', Col χ st m C x a q → Col χ st m C x a q' → q = q') ∧
    ∀ q q', Col χ st m C x a q → Col χ st m C a x q' → (q = 0 ∧ q' = 0) ∨ (q ≠ 0 ∧ q' ≠ 0 ∧ q + q' = m + 2) := by
  have hm : 1 ≤ m := by omega
  have hh := FMSH.ho2 hM χ
  have hLL : LL = m * χ.order + 2 := rfl
  have par : ∀ (i j n : ℕ), (-1 : ℝ) ^ i = (-1) ^ n * (-1) ^ j → (i + j + n) % 2 = 0 := fun i j n h => by
    have h2 : (-1 : ℝ) ^ (i + j + n) = 1 := by
      rw [show i + j + n = i + (n + j) by ring, pow_add, pow_add (-1 : ℝ) n j, h, ← pow_add, ← mul_pow]
      norm_num
    exact Nat.even_iff.1 ((neg_one_pow_eq_one_iff_even (by norm_num)).1 h2)
  have nz : ∀ j : ℕ, (-1 : ℝ) ^ j ≠ 0 := fun j => pow_ne_zero _ (by norm_num)
  obtain ⟨k, k1, k2, k3⟩ := kex hM χ hst hB hm2 hC ha
  obtain ⟨k', k1', k2', k3'⟩ := kex hM χ hst hB hm2 hC hx
  constructor
  · intro q q' hq hq'
    rcases k3 x hx h0 h1 q hq with ⟨a1, a2⟩ | ⟨j, a1, a2, a3, a4, a5⟩ <;> rcases k3 x hx h0 h1 q' hq' with ⟨b1, b2⟩ | ⟨i, b1, b2, b3, b4, b5⟩
    · omega
    · rw [a2] at b3; exact absurd b3.symm (nz i)
    · rw [b2] at a3; exact absurd a3.symm (nz j)
    · have p := par i j 0 (by rw [pow_zero, one_mul, ← a3, ← b3])
      have c1 : (j : ℤ) - i < 2 := by by_contra h; push Not at h; nlinarith
      have c2 : (i : ℤ) - j < 2 := by by_contra h; push Not at h; nlinarith
      omega
  · intro q q' hq hq'
    have hs := ksymm hM χ hst hm hC.1 ha hx h0 h1 k1 k2 k1' k2'
    have hq2 := col_lift hM χ hst (x₀ := shk χ st m 1 a) ⟨1, rfl⟩ hq'
    have ta : (shk χ st m 1 a).1 = a.1 + LL := by rw [sh_fst', one_mul]
    rcases k3 x hx h0 h1 q hq with ⟨a1, a2⟩ | ⟨j, a1, a2, a3, a4, a5⟩ <;>
      rcases k3' _ (hC.1.sh a ha 1) (by omega) (by omega) q' hq2 with ⟨b1, b2⟩ | ⟨i, b1, b2, b3, b4, b5⟩
    · exact Or.inl ⟨a1, b1⟩
    · rw [hs, a2, mul_zero] at b3; exact absurd b3.symm (nz i)
    · rw [hs, a3] at b2; exact absurd b2 (mul_ne_zero (nz m) (nz j))
    · right
      rw [hs, a3] at b3
      have p := par i j m b3.symm
      rw [ta] at b4 b5
      have c1 : (i : ℤ) + j - 2 < m := by by_contra h; push Not at h; nlinarith
      have c2 : (m : ℤ) < i + j + 2 := by by_contra h; push Not at h; nlinarith
      omega

include hM hst in
theorem sumn_pf (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) : SUMN χ st m := by
  intro C hC a ha x hx hne
  obtain ⟨i, i1, i2⟩ := win_ex hM χ (st := st) (m := m) a.1 x
  have hx0 := hC.1.sh x hx i
  have b1 : ∀ q, Col χ st m C x a q → Col χ st m C (shk χ st m i x) a q := fun q h => col_lift hM χ hst ⟨i, rfl⟩ h
  have b2 : ∀ q, Col χ st m C a x q → Col χ st m C a (shk χ st m i x) q := fun q h => col_base hM χ hst (by omega) hC.1 i h
  obtain ⟨q, hq⟩ := col_ex hM χ hst hm2 hC ha x
  rcases i1.lt_or_eq with h | h
  · obtain ⟨p1, p2⟩ := pair_pf hM χ hst hB hm2 hC ha hx0 h (by omega)
    exact ⟨⟨q, hq, fun q' hq' => p1 _ _ (b1 _ hq') (b1 _ hq)⟩, fun q q' h h' => p2 _ _ (b1 _ h) (b2 _ h')⟩
  · have z : ∀ q, Col χ st m C x a q → q = 0 := fun q h1 => col_same hM χ hst hC.1 h.symm (b1 q h1)
    have z' : ∀ q, Col χ st m C a x q → q = 0 := fun q h1 => col_same hM χ hst hC.1 h (b2 q h1)
    exact ⟨⟨q, hq, fun q' hq' => (z _ hq').trans (z _ hq).symm⟩, fun q q' h h' => Or.inl ⟨z _ h, z' _ h'⟩⟩

include hM hst in
theorem times_pf (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) : TIMES χ st m := by
  intro C hC a ha x hx hne q hq q0 h0 h1 u r r0 r1 hs
  have hh := FMSH.ho2 hM χ
  obtain ⟨k, k1, k2, k3⟩ := kex hM χ hst hB hm2 hC ha
  obtain ⟨j, a1, a2, a3, a4, a5⟩ := (k3 x hx (by omega) (by omega) q hq).resolve_left fun h => q0 h.1
  rw [hs] at a4 a5
  have c1 : u < (j : ℤ) + 1 := by by_contra h; push Not at h; nlinarith
  have c2 : (j : ℤ) - 1 ≤ u := by by_contra h; push Not at h; nlinarith
  have c3 : r ≤ 2 → (j : ℤ) - 1 < u := fun hr => by by_contra h; push Not at h; nlinarith
  refine ⟨by omega, fun hr => ?_⟩
  have := c3 hr; omega

end A

theorem unitProof_COLOUR : UNIT_COLOUR := by
  intro B W _ _ _ _ M cs hM hB χ m hm2 st hst
  exact ⟨coef_pf hM χ hst hB hm2, sumn_pf hM χ hst hB hm2, times_pf hM χ hst hB hm2⟩

end OBCOL
