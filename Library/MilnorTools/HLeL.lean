/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RelNonneg
public import Library.MilnorTools.FlipInj

@[expose] public section

/-!
# The flip rule for the colours of an `m`-cluster

HAND PROOF. Let `C` be an `m`-cluster and `a` in `C`. The complements of `C - a` form a chain `e_0 = a, e_1, ...`, and consecutive ones satisfy `l(e_k) + l(e_(k+1)) = ∑ K_k(x) l(x)`, a sum over the elements `x` of `C - a` between them (`chn_ex`). The elements of a cluster are independent, so the coefficients are unique (`rel_uniq`), and the shift carries them along (`rel_sh`, `chn_K`).
1. The colour `q(x)` of `x` towards `a` is `j + 1` if `K_j(x) ≠ 0` for a `j ≤ m`, and 0 if there is no such `j`. Put `val 0 = 0` and `val q = -(-1)^q` for `q > 0`.
2. `tele`, `alt_val`, `column`: the alternating sum of the relations telescopes, and the last complement of the chain is, up to the sign, the image of `a` under the rotation `γ`. So `l(a) + γ l(a) = ∑ val (q(x)) l(x)`, a sum over a window.
3. `rule_i`: after the flip at `a` the chain starts one step later. So a colour 0 stays 0, a colour 1 becomes `m + 1`, and each other colour falls by one.
4. `col_mono`, `excl_A`, `excl_B`: in one window a later place has a larger colour, and this decides if the next complement is in the window of a given element.
5. `signs` compares the column of an element `l` before and after the flip, by the uniqueness of the coefficients. `tim` gives the colour from the difference of the times, divided by `h`.
6. `core` joins steps 3 to 5 for a pair of elements different from `a`. It is a long comparison by cases: the signs of the coefficients and the order of the times. In each case the new colour is the one of the mutation rule for coloured quivers.
7. `flip_fan`: the table of the colours changes by this mutation, and it has the shift property at `a`.

FIDELITY. This is a support file and states no printed result. `flip_fan` has named hypotheses: the existence and uniqueness of the colours with `q + q' = m + 2` or both 0 (`SUMN`), the rule for the coefficients (`COEF`), and the relation between colour and time (`TIMES`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL COLRULE

open FIVEFLIPS (Rem Add)

section Stmt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `q` is the table of the colours of the labelled `m`-cluster `C` with the lifts `z i`: `q i j = q(z i; z j)` for `i ≠ j` -/
def CTab (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (z : B → ℤ × B) (q : B → B → ℤ) : Prop :=
  ∀ i j, i ≠ j → ∃ n : ℕ, q i j = n ∧ Col χ st m C (z i) (z j) n

end Stmt

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL

open FIVEFLIPS (Rem)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)}

theorem rel_sum {b b' : ℤ × B} {κ : (ℤ × B) →₀ ℝ} (h : Rel χ N b b' κ) {Z : Finset (ℤ × B)} (hZ : ∀ x ∈ N, b.1 < x.1 → x.1 < b'.1 → x ∈ Z) :
    lv χ b + lv χ b' = ∑ z ∈ Z, κ z • lv χ z := by
  rw [h.2]
  exact Finsupp.sum_of_support_subset _ (fun x hx => hZ x (h.1 x hx).1 (h.1 x hx).2.1 (h.1 x hx).2.2) _ (fun _ _ => zero_smul _ _)

theorem rel_mem {b b' : ℤ × B} {κ : (ℤ × B) →₀ ℝ} (h : Rel χ N b b' κ) {x : ℤ × B} (hx : κ x ≠ 0) : x ∈ N ∧ b.1 < x.1 ∧ x.1 < b'.1 := h.1 x (Finsupp.mem_support_iff.2 hx)

include hM in
theorem rel_uniq (hN : IsPC χ st m N) {b b' : ℤ × B} {κ κ' : (ℤ × B) →₀ ℝ} (hb : b'.1 ≤ b.1 + LL) (h : Rel χ N b b' κ) (h' : Rel χ N b b' κ') : κ = κ' := by
  have hZ : ∀ x ∈ N, b.1 < x.1 → x.1 < b'.1 → x ∈ Wn χ m N b.1 := fun x hx h1 h2 => (mem_Wn χ).2 ⟨hx, by omega, by omega⟩
  have h1 := (rel_sum χ h hZ).symm.trans (rel_sum χ h' hZ)
  have h2 := l_zero hM χ (Wn_Cmp hM χ hN b.1) (fun z => κ z - κ' z) (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
  ext x
  by_cases hx : κ x = 0 ∧ κ' x = 0
  · rw [hx.1, hx.2]
  · have h3 : x ∈ N ∧ b.1 < x.1 ∧ x.1 < b'.1 := by
      by_cases h0 : κ x = 0
      · exact rel_mem χ h' (fun h4 => hx ⟨h0, h4⟩)
      · exact rel_mem χ h h0
    exact sub_eq_zero.1 (h2 x (hZ x h3.1 h3.2.1 h3.2.2))

include hM hst in
theorem shk_inj (k : ℤ) : Function.Injective (shk χ st m k) := fun x y h => by
  have := congrArg (shk χ st m (-k)) h
  rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this

include hM hst in
/-- the relations move with the shift -/
theorem rel_sh (hm : 1 ≤ m) (hN : IsPC χ st m N) (p : ℤ) {b b' : ℤ × B} {κ : (ℤ × B) →₀ ℝ} (h : Rel χ N b b' κ) :
    Rel χ N (shk χ st m p b) (shk χ st m p b') (κ.mapDomain (shk χ st m p)) := by
  have hi := shk_inj hM χ hst (m := m) p
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    have h1 := h.1 y hy
    have t0 := sh_fst' (st := st) (m := m) χ p b
    have t1 := sh_fst' (st := st) (m := m) χ p b'
    have t2 := sh_fst' (st := st) (m := m) χ p y
    refine ⟨hN.sh y h1.1 p, ?_, ?_⟩
    · rw [t0, t2]; exact Int.add_lt_add_right h1.2.1 _
    · rw [t1, t2]; exact Int.add_lt_add_right h1.2.2 _
  · have k1 : ∀ x, lv χ (shk χ st m p x) = sg (m * p) • ρ cs (gg ^ p) (lv χ x) := fun x => by rw [lv_sh hM χ hm hst p x, sgv_sg]
    have k2 := congrArg (fun v => sg (m * p) • ρ cs (gg ^ p) v) h.2
    rw [map_add, smul_add, ← k1, ← k1] at k2
    refine k2.trans ?_
    rw [Finsupp.sum_mapDomain_index_inj hi]
    unfold Finsupp.sum
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show sg (m * p) • ρ cs (gg ^ p) (κ x • lv χ x) = κ x • lv χ (shk χ st m p x)
    rw [k1, map_smul, smul_comm]

/-- the chain of the complements of `C - a` with its relations -/
structure Chn (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (a : ℤ × B) (e : ℤ → ℤ × B) (K : ℤ → (ℤ × B) →₀ ℝ) : Prop where
  lst : Lst χ st m (Rem χ st m C a) e
  zero : e 0 = a
  rel : ∀ k, Rel χ (Rem χ st m C a) (e k) (e (k + 1)) (K k)

include hM hst in
theorem chn_ex (hm2 : 2 ≤ m) (hC : IsCl χ st m C) {a : ℤ × B} (ha : a ∈ C) : ∃ e K, Chn χ st m C a e K := by
  obtain ⟨h1, h2, -⟩ := rd_of hM χ (by omega) hst hC ha
  obtain ⟨e, he, h0⟩ := lst_ex hM χ hst hm2 h1 h2
  choose K hK using he.rel
  exact ⟨e, K, he, h0, hK⟩

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL

open FIVEFLIPS (Rem)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)} {a l x y : ℤ × B} {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ}

include hM hst in
theorem rem_pc (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) : IsRd χ st m (Rem χ st m C a) := (rd_of hM χ (by omega) hst hC ha).1

theorem h_le_L (hm2 : 2 ≤ m) : (χ.order : ℤ) ≤ LL := by
  unfold Lp; nlinarith [show (2 : ℤ) ≤ m by exact_mod_cast hm2, show (0 : ℤ) ≤ χ.order by positivity]

/-- a coefficient that is not 0 gives the colour -/
theorem col_of (h : Chn χ st m C a e K) {j : ℕ} (hj : j ≤ m) {x' : ℤ × B} (hx : SL χ st m x x') (h0 : K j x' ≠ 0) : Col χ st m C x a (j + 1) :=
  ⟨e, h.lst, h.zero, .inl ⟨j, K j, x', hj, rfl, h.rel j, hx, h0⟩⟩

variable (hS : SUMN χ st m)

include hS

theorem col_ex (hC : IsCl χ st m C) (ha : a ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m a x) : ∃ q, Col χ st m C x a q := (hS C hC a ha x hx hne).1.exists

theorem col_un (hC : IsCl χ st m C) (ha : a ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m a x) {q q' : ℕ} (h : Col χ st m C x a q) (h' : Col χ st m C x a q') : q = q' := (hS C hC a ha x hx hne).1.unique h h'

include hM hst in
/-- the colour gives a coefficient that is not 0, in the given chain -/
theorem col_pos (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (h : Chn χ st m C a e K) (ha : a ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m a x) {q : ℕ} (hq : Col χ st m C x a q) (q0 : q ≠ 0) :
    ∃ (j : ℕ) (x' : ℤ × B), j ≤ m ∧ q = j + 1 ∧ SL χ st m x x' ∧ K j x' ≠ 0 := by
  by_contra hno
  push Not at hno
  refine q0 (col_un χ hS hC ha hx hne hq ⟨e, h.lst, h.zero, .inr ⟨rfl, fun j κ x' hj hR hs => ?_⟩⟩)
  by_contra h0
  have e1 : κ = K j := rel_uniq hM χ (rem_pc hM χ hst hm2 hC ha).pc (by have := h.lst.hi j; have := h_le_L χ hm2; omega) hR (h.rel j)
  rw [e1] at h0
  have h1 := col_of χ h hj hs h0
  have h2 := col_un χ hS hC ha hx hne hq h1
  exact h0 (hno j x' hj h2 hs)

omit hS in
include hM hst in
theorem lst_top (h : Chn χ st m C a e K) : (e ((m : ℤ) + 1)).1 = a.1 + LL := by
  have := h.lst.sh 0
  rw [zero_add] at this
  rw [this, sh_fst', h.zero, one_mul]

omit hS in
include hM hst in
/-- the places of a relation are strictly between the times of `a` and `sh a` -/
theorem rel_in (h : Chn χ st m C a e K) {j : ℕ} (hj : j ≤ m) (h0 : K j x ≠ 0) : x ∈ Rem χ st m C a ∧ (e j).1 < x.1 ∧ x.1 < (e (j + 1)).1 ∧ a.1 < x.1 ∧ x.1 < a.1 + LL := by
  have h1 := rel_mem χ (h.rel j) h0
  have h2 := lst_mono χ h.lst (show (0 : ℤ) ≤ j by positivity)
  have h3 := lst_mono χ h.lst (show ((j : ℤ) + 1) ≤ m + 1 by exact_mod_cast Nat.succ_le_succ hj)
  rw [h.zero] at h2
  rw [lst_top hM χ hst h] at h3
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_, ?_⟩ <;> push_cast at h3 <;> omega

include hM hst in
/-- the same for a place in the window that starts at `a` -/
theorem col_win (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (h : Chn χ st m C a e K) (ha : a ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m a x) (w1 : a.1 ≤ x.1) (w2 : x.1 ≤ a.1 + LL - 1) {q : ℕ} (hq : Col χ st m C x a q) (q0 : q ≠ 0) :
    ∃ j : ℕ, j ≤ m ∧ q = j + 1 ∧ K j x ≠ 0 := by
  obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h ha hx hne hq q0
  have h4 := rel_in hM χ hst h hj h3
  have e1 : x = x' := win_ne hM χ (s := a.1) ⟨w1, w2⟩ ⟨by omega, by omega⟩ h2
  exact ⟨j, hj, h1, e1 ▸ h3⟩

/-- the value of a colour: `-(-1)^q`, and 0 for the colour 0 -/
noncomputable def val (q : ℕ) : ℝ := if q = 0 then 0 else -(-1) ^ q

omit hS in
theorem tele {E : Type*} [AddCommGroup E] [Module ℝ E] (v : ℕ → E) (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j • (v j + v (j + 1)) = v 0 + (-1 : ℝ) ^ n • v (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; module

variable (hE : COEF χ st m)

include hE

include hM hst in
/-- the alternating sum of the coefficients at one place -/
theorem alt_val (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (h : Chn χ st m C a e K) (ha : a ∈ C) (hx : x ∈ Rem χ st m C a) (w1 : a.1 ≤ x.1) (w2 : x.1 ≤ a.1 + LL - 1) {q : ℕ} (hq : Col χ st m C x a q) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * K j x = val q := by
  unfold val
  split_ifs with q0
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases h0 : K j x = 0
    · rw [h0, mul_zero]
    · have := col_un χ hS hC ha hx.1 hx.2 hq (col_of χ h hj' (SL_refl χ x) h0)
      omega
  · obtain ⟨j0, hj0, e1, h1⟩ := col_win hM χ hst hS hm2 hC h ha hx.1 hx.2 w1 w2 hq q0
    rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_range.2 (by omega)) fun j hj hne => ?_]
    · rcases hE _ e (rem_pc hM χ hst hm2 hC ha) h.lst j0 (K j0) (h.rel j0) x with h2 | h2
      · exact absurd h2 h1
      · rw [h2, e1, pow_succ]; ring
    · have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      by_cases h0 : K j x = 0
      · rw [h0, mul_zero]
      · have := col_un χ hS hC ha hx.1 hx.2 hq (col_of χ h hj' (SL_refl χ x) h0)
        omega

include hM hst in
theorem column (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (q : ℤ × B → ℕ) (hq : ∀ x ∈ Wn χ m (Rem χ st m C a) a.1, Col χ st m C x a (q x)) :
    lv χ a + ρ cs gg (lv χ a) = ∑ x ∈ Wn χ m (Rem χ st m C a) a.1, val (q x) • lv χ x := by
  obtain ⟨e, K, h⟩ := chn_ex hM χ hst hm2 hC ha
  have h1 := tele (fun j : ℕ => lv χ (e j)) m
  have h2 : ∀ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j • (lv χ (e j) + lv χ (e ((j + 1 : ℕ) : ℤ))) = ∑ x ∈ Wn χ m (Rem χ st m C a) a.1, ((-1 : ℝ) ^ j * K j x) • lv χ x := fun j hj => by
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h3 := rel_sum χ (h.rel j) (Z := Wn χ m (Rem χ st m C a) a.1) fun x hx t1 t2 => by
      have s2 := lst_mono χ h.lst (show (0 : ℤ) ≤ j by positivity)
      have s3 := lst_mono χ h.lst (show ((j : ℤ) + 1) ≤ m + 1 by exact_mod_cast Nat.succ_le_succ hj')
      rw [h.zero] at s2
      rw [lst_top hM χ hst h] at s3
      exact (mem_Wn χ).2 ⟨hx, by omega, by omega⟩
    push_cast
    rw [h3, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl h2, Finset.sum_comm] at h1
  have h4 : lv χ (e ((0 : ℕ) : ℤ)) + (-1 : ℝ) ^ m • lv χ (e ((m + 1 : ℕ) : ℤ)) = lv χ a + ρ cs gg (lv χ a) := by
    have h5 := h.lst.sh 0
    rw [zero_add] at h5
    push_cast
    rw [h5, h.zero, lv_sh hM χ (by omega) hst, sgv_sg, zpow_one, mul_one, smul_smul]
    have h6 : (-1 : ℝ) ^ m * sg m = 1 := by
      unfold sg
      split_ifs with h7
      · rw [(Int.even_natCast m).1 h7 |>.neg_one_pow, one_mul]
      · rw [(Nat.not_even_iff_odd.1 fun h8 => h7 ((Int.even_natCast m).2 h8)).neg_one_pow]; norm_num
    rw [h6, one_smul]
  rw [← h4, ← h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h7 := (mem_Wn χ).1 hx
  rw [← Finset.sum_smul, alt_val hM χ hst hS hE hm2 hC h ha h7.1 h7.2.1 h7.2.2 (hq x hx)]

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL

open FIVEFLIPS (Rem)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)} {a l i x y : ℤ × B} {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ}

include hM hst in
theorem rem_shk (p : ℤ) (a : ℤ × B) : Rem χ st m C (shk χ st m p a) = Rem χ st m C a := by
  ext x
  exact and_congr_right fun _ => not_congr ⟨fun h => SL_trans hM χ hst ⟨p, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨p, rfl⟩) h⟩

include hM hst in
/-- the chain that starts at another lift -/
theorem chn_sh (h : Chn χ st m C a e K) (p : ℤ) : Chn χ st m C (shk χ st m p a) (fun k => e (k + p * (m + 1))) (fun k => K (k + p * (m + 1))) := by
  have e1 := rem_shk hM χ hst (C := C) (m := m) p a
  have s : ∀ k t : ℤ, k + t + p * (m + 1) = k + p * (m + 1) + t := fun k t => by ring
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [e1]
    refine ⟨fun k => h.lst.cp _, fun b hb => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k j hj => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := h.lst.all b hb; exact ⟨k - p * (m + 1), by rw [sub_add_cancel]; exact hk⟩
    · rw [s]; exact h.lst.lo _
    · rw [s]; exact h.lst.hi _
    · rw [s]; exact h.lst.two _
    · rw [s]; exact h.lst.sh _
    · rw [s]; exact h.lst.val _ j hj
    · rw [s]; exact h.lst.rel _
  · show e (0 + p * (m + 1)) = _
    rw [lst_shk hM χ hst h.lst, h.zero]
  · rw [e1, s]; exact h.rel _

variable (hS : SUMN χ st m)

include hS

include hM hst in
theorem col_sh (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m a x) (p : ℤ) {q : ℕ} (hq : Col χ st m C x a q) : Col χ st m C x (shk χ st m p a) q := by
  obtain ⟨e, K, h⟩ := chn_ex hM χ hst hm2 hC ha
  have h' := chn_sh hM χ hst h p
  have ha' := hC.1.sh a ha p
  have hne' : ¬ SL χ st m (shk χ st m p a) x := fun h1 => hne (SL_trans hM χ hst ⟨p, rfl⟩ h1)
  obtain ⟨q', hq'⟩ := col_ex χ hS hC ha' hx hne'
  suffices h0 : q = q' by rw [h0]; exact hq'
  have hpc := (rem_pc hM χ hst hm2 hC ha).pc
  have key : ∀ j : ℕ, j ≤ m → ((∃ x', SL χ st m x x' ∧ K j x' ≠ 0) ↔ ∃ x', SL χ st m x x' ∧ K (j + p * (m + 1)) x' ≠ 0) := fun j hj => by
    have hh := h_le_L χ hm2
    have u1 : K (j + p * (m + 1)) = (K j).mapDomain (shk χ st m p) := by
      refine rel_uniq hM χ hpc (by have := h.lst.hi (j + p * (m + 1)); omega) (h.rel _) ?_
      have := rel_sh hM χ hst (by omega) hpc p (h.rel j)
      rw [← lst_shk hM χ hst h.lst, ← lst_shk hM χ hst h.lst] at this
      rwa [show (j : ℤ) + p * (m + 1) + 1 = j + 1 + p * (m + 1) by ring]
    have hi := shk_inj hM χ hst (m := m) p
    rw [u1]
    constructor
    · rintro ⟨x', h1, h2⟩
      exact ⟨shk χ st m p x', SL_trans hM χ hst h1 ⟨p, rfl⟩, by rwa [Finsupp.mapDomain_apply_of_injective hi]⟩
    · rintro ⟨x', h1, h2⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h2))
      exact ⟨y, SL_trans hM χ hst h1 (SL_symm hM χ hst ⟨p, rfl⟩), Finsupp.mem_support_iff.1 hy⟩
  by_cases q0 : q = 0
  · by_contra hne0
    obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h' ha' hx hne' hq' (fun h => hne0 (q0.trans h.symm))
    obtain ⟨y, h4, h5⟩ := (key j hj).2 ⟨x', h2, h3⟩
    have := col_un χ hS hC ha hx hne hq (col_of χ h hj h4 h5)
    omega
  · obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h ha hx hne hq q0
    obtain ⟨y, h4, h5⟩ := (key j hj).1 ⟨x', h2, h3⟩
    exact h1.trans (col_un χ hS hC ha' hx hne' (col_of χ h' hj h4 h5) hq')

omit hS in
include hM hst in
theorem col_sh1 (hxy : SL χ st m x y) {q : ℕ} (hq : Col χ st m C x a q) : Col χ st m C y a q := by
  obtain ⟨e, h1, h2, h3⟩ := hq
  refine ⟨e, h1, h2, ?_⟩
  rcases h3 with ⟨j, κ, x', hj, h4, h5, h6, h7⟩ | ⟨h4, h5⟩
  · exact .inl ⟨j, κ, x', hj, h4, h5, SL_trans hM χ hst (SL_symm hM χ hst hxy) h6, h7⟩
  · exact .inr ⟨h4, fun j κ x' hj hR hs => h5 j κ x' hj hR (SL_trans hM χ hst hxy hs)⟩

include hM hst in
/-- places in the time order have colours in this order -/
theorem col_mono (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (hl : l ∈ C) (hx : x ∈ C) (hy : y ∈ C) (hnx : ¬ SL χ st m l x) (hny : ¬ SL χ st m l y) (w1 : l.1 ≤ x.1) (w2 : x.1 ≤ y.1) (w3 : y.1 ≤ l.1 + LL - 1)
    {p q : ℕ} (hp : Col χ st m C x l p) (hq : Col χ st m C y l q) (p0 : p ≠ 0) (q0 : q ≠ 0) : p ≤ q := by
  obtain ⟨e, K, h⟩ := chn_ex hM χ hst hm2 hC hl
  obtain ⟨j, hj, h1, h2⟩ := col_win hM χ hst hS hm2 hC h hl hx hnx w1 (by omega) hp p0
  obtain ⟨j', hj', h1', h2'⟩ := col_win hM χ hst hS hm2 hC h hl hy hny (by omega) w3 hq q0
  have r1 := rel_in hM χ hst h hj h2
  have r2 := rel_in hM χ hst h hj' h2'
  by_contra hlt
  have := lst_mono χ h.lst (show (j' : ℤ) + 1 ≤ j by omega)
  omega

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL

open FIVEFLIPS (Rem)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)} {a b l i x y : ℤ × B} {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ}

/-- the comparison of two expansions -/
theorem lin {Z : Finset (ℤ × B)} {s : ℤ} (hM : IsIrreducible M) (hZ : Cmp χ m s (insert a Z)) (haZ : a ∉ Z) {r k1 k2 : ℝ} {c k k' : ℤ × B → ℝ} (hb : lv χ b = r • lv χ a + ∑ z ∈ Z, c z • lv χ z)
    (h : k1 • lv χ a + ∑ z ∈ Z, k z • lv χ z = k2 • lv χ b + ∑ z ∈ Z, k' z • lv χ z) : k1 = r * k2 ∧ ∀ z ∈ Z, k z = k' z + k2 * c z := by
  have hza : ∀ z ∈ Z, ¬ z = a := fun z hz h0 => haZ (by rw [← h0]; exact hz)
  have h1 := l_zero hM χ hZ (fun z => if z = a then k1 - r * k2 else k z - k' z - k2 * c z) (by
    rw [Finset.sum_insert haZ, ite_eq_left rfl]
    have : ∑ z ∈ Z, (if z = a then k1 - r * k2 else k z - k' z - k2 * c z) • lv χ z = ∑ z ∈ Z, (k z • lv χ z - k' z • lv χ z - k2 • c z • lv χ z) :=
      Finset.sum_congr rfl fun z hz => by rw [ite_eq_right (hza z hz), sub_smul, sub_smul, mul_smul]
    rw [this, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hb] at h
    have h2 : ∑ z ∈ Z, k z • lv χ z = k2 • (r • lv χ a + ∑ z ∈ Z, c z • lv χ z) + ∑ z ∈ Z, k' z • lv χ z - k1 • lv χ a := by rw [← h]; abel
    rw [h2]; module)
  refine ⟨?_, fun z hz => ?_⟩
  · have := h1 a (Finset.mem_insert_self _ _)
    rw [ite_eq_left rfl] at this; linarith
  · have := h1 z (Finset.mem_insert_of_mem hz)
    rw [ite_eq_right (hza z hz)] at this; linarith

include hM in
/-- the window that starts at `l` -/
theorem wn_ins (hl : ¬ SL χ st m l b) (w1 : l.1 ≤ b.1) (w2 : b.1 ≤ l.1 + LL - 1) : Wn χ m (Rem χ st m (ad χ st m N b) l) l.1 = insert b (Wn χ m (Rem χ st m N l) l.1) := by
  ext x
  rw [Finset.mem_insert, mem_Wn, mem_Wn]
  constructor
  · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
    · exact .inr ⟨⟨h1, h2⟩, h3⟩
    · exact .inl (win_ne hM χ ⟨w1, w2⟩ h3 h1).symm
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨ad_self χ x, hl⟩, w1, w2⟩
    · exact ⟨⟨.inl h1, h2⟩, h3⟩

include hM hst in
theorem rem_ad (hm2 : 2 ≤ m) (hN : IsRd χ st m N) (hb : Cpn χ st m N b) : Rem χ st m (ad χ st m N b) b = N := by
  ext x
  exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, fun h1 => not_SL hM χ (by omega) hst hN hb h (SL_symm hM χ hst h1)⟩⟩

include hM hst in
theorem ad_rem (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) : ad χ st m (Rem χ st m C a) a = C := (rd_of hM χ (by omega) hst hC ha).2.2

include hM hst in
/-- the chain of the next complement -/
theorem chn_next (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) : Chn χ st m (ad χ st m (Rem χ st m C a) (e 1)) (e 1) (fun k => e (k + 1)) (fun k => K (k + 1)) := by
  have e1 := rem_ad hM χ hst hm2 (rem_pc hM χ hst hm2 hC ha) (h.lst.cp 1)
  have s : ∀ k t : ℤ, k + t + 1 = k + 1 + t := fun k t => by ring
  refine ⟨?_, by rw [zero_add], fun k => ?_⟩
  · rw [e1]
    refine ⟨fun k => h.lst.cp _, fun b hb => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k j hj => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := h.lst.all b hb; exact ⟨k - 1, by rw [sub_add_cancel]; exact hk⟩
    · exact h.lst.lo _
    · exact h.lst.hi _
    · rw [s]; exact h.lst.two _
    · rw [s]; exact h.lst.sh _
    · rw [s]; exact h.lst.val _ j hj
    · exact h.lst.rel _
  · rw [e1]; exact h.rel _

include hM hst in
theorem chn_K (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) (j p : ℤ) : K (j + p * (m + 1)) = (K j).mapDomain (shk χ st m p) := by
  have hpc := (rem_pc hM χ hst hm2 hC ha).pc
  have hh := h_le_L χ hm2
  refine rel_uniq hM χ hpc (by have := h.lst.hi (j + p * (m + 1)); omega) (h.rel _) ?_
  have := rel_sh hM χ hst (by omega) hpc p (h.rel j)
  rw [← lst_shk hM χ hst h.lst, ← lst_shk hM χ hst h.lst] at this
  rwa [show j + p * (m + 1) + 1 = j + 1 + p * (m + 1) by ring]

variable (hS : SUMN χ st m)

include hS

include hM hst in
theorem rule_i (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) (hx : x ∈ C) (hne : ¬ SL χ st m a x) {q q' : ℕ} (hq : Col χ st m C x a q)
    (hq' : Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) x (e 1) q') : q' = if q = 0 then 0 else if q = 1 then m + 1 else q - 1 := by
  have h' := chn_next hM χ hst hm2 hC ha h
  have hC' := (h.lst.cp 1).2
  have hi := shk_inj hM χ hst (m := m) 1
  have hxN : x ∈ Rem χ st m C a := ⟨hx, hne⟩
  have hne' : ¬ SL χ st m (e 1) x := fun h1 => not_SL hM χ (by omega) hst (rem_pc hM χ hst hm2 hC ha) (h.lst.cp 1) hxN (SL_symm hM χ hst h1)
  have u := fun {q''} (h2 : Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) x (e 1) q'') => col_un χ hS hC' (ad_self χ _) (.inl hxN) hne' hq' h2
  have km : K ((m : ℤ) + 1) = (K 0).mapDomain (shk χ st m 1) := by have := chn_K hM χ hst hm2 hC ha h 0 1; rwa [zero_add, one_mul] at this
  split_ifs with q0 q1
  · by_contra h0
    obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC' h' (ad_self χ _) (.inl hxN) hne' hq' h0
    rcases hj.lt_or_eq with hj' | rfl
    · have := col_un χ hS hC ha hx hne hq (col_of χ h (j := j + 1) (by omega) h2 (by push_cast; exact h3))
      omega
    · rw [km] at h3
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h3))
      have := col_un χ hS hC ha hx hne hq (col_of χ h (j := 0) (by omega) (SL_trans hM χ hst h2 (SL_symm hM χ hst ⟨1, rfl⟩)) (Finsupp.mem_support_iff.1 hy))
      omega
  · obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h ha hx hne hq q0
    have j0 : j = 0 := by omega
    subst j0
    exact u (col_of χ h' (j := m) le_rfl (SL_trans hM χ hst h2 ⟨1, rfl⟩) (by rw [km, Finsupp.mapDomain_apply_of_injective hi]; exact h3))
  · obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h ha hx hne hq q0
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := u (col_of χ h' (j := j) (by omega) h2 (by push_cast at h3; exact h3))
    omega

include hM hst in
/-- if the next complement is in the window that starts at `l`, then `q(l; a) ≠ 1` -/
theorem excl_A (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) (hl : l ∈ C) (hne : ¬ SL χ st m a l) (w1 : l.1 ≤ a.1) (w2 : (e 1).1 ≤ l.1 + LL - 1) : ¬ Col χ st m C l a 1 := fun hq => by
  obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h ha hl hne hq one_ne_zero
  have j0 : j = 0 := by omega
  subst j0
  have r := rel_in hM χ hst h hj h3
  have r3 : x'.1 < (e 1).1 := r.2.2.1
  have hL := L_pos hM χ (m := m)
  have : l = x' := win_ne hM χ (s := l.1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ h2
  rw [this] at w1; omega

include hM hst in
/-- if not, then `q(l; a) ≤ 1` -/
theorem excl_B (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) (hl : l ∈ C) (hne : ¬ SL χ st m a l) (w1 : a.1 ≤ l.1 + LL - 1) (w2 : l.1 + LL ≤ (e 1).1) {q : ℕ} (hq : Col χ st m C l a q) : q ≤ 1 := by
  by_contra h0
  obtain ⟨j, x', hj, h1, h2, h3⟩ := col_pos hM χ hst hS hm2 hC h ha hl hne hq (by omega)
  have r := rel_in hM χ hst h hj h3
  have s1 := lst_mono χ h.lst (show (1 : ℤ) ≤ j by omega)
  have hL := L_pos hM χ (m := m)
  have t := sh_fst' (st := st) (m := m) χ (-1) x'
  have : l = shk χ st m (-1) x' := win_ne hM χ (s := l.1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (SL_trans hM χ hst h2 ⟨-1, rfl⟩)
  rw [this, t] at w2; omega

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL

open FIVEFLIPS (Rem)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)} {a b l i x y : ℤ × B} {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ}

theorem val_cases (q : ℕ) : (q = 0 ∧ val q = 0) ∨ (q ≠ 0 ∧ q % 2 = 0 ∧ val q = -1) ∨ (q ≠ 0 ∧ q % 2 = 1 ∧ val q = 1) := by
  unfold val
  by_cases h : q = 0
  · exact .inl ⟨h, ite_eq_left h⟩
  · rw [ite_eq_right h]
    rcases Nat.even_or_odd q with h1 | h1
    · exact .inr (.inl ⟨h, Nat.even_iff.1 h1, by rw [h1.neg_one_pow]⟩)
    · exact .inr (.inr ⟨h, Nat.odd_iff.1 h1, by rw [h1.neg_one_pow, neg_neg]⟩)

/-- the linear part: the other lift -/
theorem mem_Z (hM : IsIrreducible M) {s t : ℤ} (hx : x ∈ N) (h0 : l.1 ≤ s) (h1 : s < x.1) (h2 : x.1 < t) (h3 : t ≤ l.1 + LL) : x ∈ Wn χ m (Rem χ st m N l) l.1 := by
  have hL := L_pos hM χ (m := m)
  refine (mem_Wn χ).2 ⟨⟨hx, fun h => ?_⟩, by omega, by omega⟩
  have := win_ne hM χ (s := l.1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ h
  rw [this] at h0; omega

variable (hS : SUMN χ st m) (hE : COEF χ st m)

include hS hE

include hM hst in
/-- **the two columns of `l`**, before and after the flip at `a`: case A, the next complement is in the window of `l`; case B, it is not, and its lift one period before is there -/
theorem signs (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) (hl : l ∈ C) (hne : ¬ SL χ st m a l) (w1 : l.1 ≤ a.1) (w2 : a.1 ≤ l.1 + LL - 1) :
    ∃ b, SL χ st m (e 1) b ∧ l.1 ≤ b.1 ∧ b.1 ≤ l.1 + LL - 1 ∧ ∀ q q' : ℤ × B → ℕ, (∀ x ∈ Wn χ m (Rem χ st m C l) l.1, Col χ st m C x l (q x)) →
      (∀ x ∈ Wn χ m (Rem χ st m (ad χ st m (Rem χ st m C a) (e 1)) l) l.1, Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) x l (q' x)) →
      ((e 1).1 ≤ l.1 + LL - 1 ∧ b = e 1 ∧ val (q a) = -val (q' b) ∧ ∀ z ∈ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1, val (q z) = val (q' z) + val (q' b) * K 0 z) ∨
      (l.1 + LL ≤ (e 1).1 ∧ val (q a) = -(-1) ^ (m - 1) * val (q' b) ∧ ∀ z ∈ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1, ∃ c : ℝ, (Col χ st m C z a 1 → c = 0) ∧ val (q z) = val (q' z) + val (q' b) * c) := by
  have hN := rem_pc hM χ hst hm2 hC ha
  have hC' := (h.lst.cp 1).2
  have hlN : l ∈ Rem χ st m C a := ⟨hl, hne⟩
  have hla : ¬ SL χ st m l a := fun h1 => hne (SL_symm hM χ hst h1)
  have hh := h_le_L χ hm2
  have hL := L_pos hM χ (m := m)
  have t1 := h.lst.lo 0
  have t2 := h.lst.hi 0
  rw [h.zero, zero_add] at t1 t2
  have hadC := ad_rem hM χ hst hm2 hC ha
  have hZ1 : Wn χ m (Rem χ st m C l) l.1 = insert a (Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1) := by
    have := wn_ins hM χ (N := Rem χ st m C a) hla w1 w2
    rwa [hadC] at this
  have haZ : a ∉ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1 := fun h1 => ((mem_Wn χ).1 h1).1.1.2 (SL_refl χ a)
  have hcmp : Cmp χ m l.1 (insert a (Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1)) := by
    rw [← hZ1]; exact Wn_Cmp hM χ (rem_pc hM χ hst hm2 hC hl).pc _
  have go : ∀ b, SL χ st m (e 1) b → l.1 ≤ b.1 → b.1 ≤ l.1 + LL - 1 → ∀ (r : ℝ) (c : ℤ × B → ℝ), lv χ b = r • lv χ a + ∑ z ∈ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1, c z • lv χ z →
      ∀ q q' : ℤ × B → ℕ, (∀ x ∈ Wn χ m (Rem χ st m C l) l.1, Col χ st m C x l (q x)) →
      (∀ x ∈ Wn χ m (Rem χ st m (ad χ st m (Rem χ st m C a) (e 1)) l) l.1, Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) x l (q' x)) →
      val (q a) = r * val (q' b) ∧ ∀ z ∈ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1, val (q z) = val (q' z) + val (q' b) * c z := by
    intro b hb b1 b2 r c hlv q q' hq hq'
    obtain ⟨p, rfl⟩ := hb
    have hlb : ¬ SL χ st m l (shk χ st m p (e 1)) := fun h1 => not_SL hM χ (by omega) hst hN (h.lst.cp 1) hlN (SL_trans hM χ hst h1 (SL_symm hM χ hst ⟨p, rfl⟩))
    have hZ2 := wn_ins hM χ (N := Rem χ st m C a) hlb b1 b2
    rw [ad_sh hM χ hst] at hZ2
    have hbZ : shk χ st m p (e 1) ∉ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1 := fun h1 =>
      not_SL hM χ (by omega) hst hN (h.lst.cp 1) ((mem_Wn χ).1 h1).1.1 (SL_symm hM χ hst ⟨p, rfl⟩)
    have c1 := column hM χ hst hS hE hm2 hC hl q hq
    have c2 := column hM χ hst hS hE hm2 hC' (.inl hlN) q' hq'
    rw [c1, hZ1, hZ2, Finset.sum_insert haZ, Finset.sum_insert hbZ] at c2
    exact lin χ hM hcmp haZ hlv c2
  by_cases hA : (e 1).1 ≤ l.1 + LL - 1
  · refine ⟨e 1, SL_refl χ _, by omega, hA, fun q q' hq hq' => .inl ⟨hA, rfl, ?_⟩⟩
    have hr := rel_sum χ (h.rel 0) (Z := Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1) fun x hx s1 s2 => by
      rw [h.zero] at s1; rw [zero_add] at s2
      exact mem_Z χ hM hx w1 s1 s2 (by omega)
    rw [h.zero, zero_add] at hr
    have := go (e 1) (SL_refl χ _) (by omega) hA (-1) (fun z => K 0 z) (by rw [← hr]; module) q q' hq hq'
    rwa [neg_one_mul] at this
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have em := lst_shk hM χ hst h.lst 1 (-1)
    have tb := sh_fst' (st := st) (m := n + 1) χ (-1) (e 1)
    rw [← em] at tb
    set k0 : ℤ := 1 + -1 * (((n + 1 : ℕ) : ℤ) + 1) with hk0
    refine ⟨e k0, by rw [em]; exact ⟨-1, rfl⟩, by omega, by omega, fun q q' hq hq' => .inr ⟨by omega, ?_⟩⟩
    have htl := tele (fun j : ℕ => lv χ (e (k0 + j))) n
    have h2 : ∀ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j • (lv χ (e (k0 + j)) + lv χ (e (k0 + ((j + 1 : ℕ) : ℤ)))) =
        ∑ x ∈ Wn χ (n + 1) (Rem χ st (n + 1) (Rem χ st (n + 1) C a) l) l.1, ((-1 : ℝ) ^ j * K (k0 + j) x) • lv χ x := fun j hj => by
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h3 := rel_sum χ (h.rel (k0 + j)) (Z := Wn χ (n + 1) (Rem χ st (n + 1) (Rem χ st (n + 1) C a) l) l.1) fun x hx s1 s2 => by
        have s3 := lst_mono χ h.lst (show k0 ≤ k0 + j by omega)
        have s4 := lst_mono χ h.lst (show k0 + j + 1 ≤ 0 by omega)
        rw [h.zero] at s4
        exact mem_Z χ hM (s := (e (k0 + j)).1) (t := (e (k0 + j + 1)).1) hx (by omega) s1 s2 (by omega)
      rw [show k0 + ((j + 1 : ℕ) : ℤ) = k0 + j + 1 by push_cast; ring, h3, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
    rw [Finset.sum_congr rfl h2, Finset.sum_comm] at htl
    rw [show k0 + ((0 : ℕ) : ℤ) = k0 by simp, show k0 + ((n + 1 : ℕ) : ℤ) = 0 by omega, h.zero] at htl
    simp only [← Finset.sum_smul] at htl
    have := go (e k0) (by rw [em]; exact ⟨-1, rfl⟩) (by omega) (by omega) (-(-1) ^ n) (fun z => ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * K (k0 + j) z)
      (by rw [htl]; module) q q' hq hq'
    refine ⟨by rw [Nat.add_sub_cancel]; exact this.1, fun z hz => ⟨_, fun hz1 => ?_, this.2 z hz⟩⟩
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases h0 : K (k0 + j) z = 0
    · rw [h0, mul_zero]
    · exfalso
      have hzN := ((mem_Wn χ).1 hz).1.1
      have h' := chn_sh hM χ hst h (-1)
      have c1 := col_of χ h' (x := z) (j := j + 1) (by omega) (SL_refl χ z) (by
        show K (((j + 1 : ℕ) : ℤ) + -1 * (((n + 1 : ℕ) : ℤ) + 1)) z ≠ 0
        rwa [show ((j + 1 : ℕ) : ℤ) + -1 * (((n + 1 : ℕ) : ℤ) + 1) = k0 + j by push_cast; omega])
      have c2 := col_sh hM χ hst hS hm2 hC ha hzN.1 hzN.2 (-1) hz1
      have := col_un χ hS hC (hC.1.sh a ha (-1)) hzN.1 (fun h1 => hzN.2 (SL_trans hM χ hst ⟨-1, rfl⟩ h1)) c1 c2
      omega

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL

open FIVEFLIPS (Rem)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)} {a b l i x y : ℤ × B} {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ}

variable (hS : SUMN χ st m) (hE : COEF χ st m) (hT : TIMES χ st m)

include hM hst hS hT in
/-- the colour and the time -/
theorem tim (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (hl : l ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m l x) (w1 : l.1 ≤ x.1) (w2 : x.1 ≤ l.1 + LL - 1) {q : ℕ} (hq : Col χ st m C x l q) (q0 : q ≠ 0) :
    (q : ℤ) = (x.1 - l.1) / χ.order + 1 ∨ (q : ℤ) = (x.1 - l.1) / χ.order + 2 := by
  obtain ⟨e, K, h⟩ := chn_ex hM χ hst hm2 hC hl
  obtain ⟨j, hj, h1, h2⟩ := col_win hM χ hst hS hm2 hC h hl hx hne w1 w2 hq q0
  have r := rel_in hM χ hst h hj h2
  have hh := ho2 hM χ
  exact (hT C hC l hl x hx hne q hq q0 (by omega) (by omega) _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) (by
    have := Int.emod_add_mul_ediv (x.1 - l.1) χ.order; linarith)).1

include hS in
theorem sumN (hC : IsCl χ st m C) (ha : a ∈ C) (hx : x ∈ C) (hne : ¬ SL χ st m a x) {q q' : ℕ} (hq : Col χ st m C x a q) (hq' : Col χ st m C a x q') : (q = 0 ∧ q' = 0) ∨ (q ≠ 0 ∧ q' ≠ 0 ∧ q + q' = m + 2) :=
  (hS C hC a ha x hx hne).2 q q' hq hq'

include hM hst hS hE hT in
theorem core (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (ha : a ∈ C) (h : Chn χ st m C a e K) (hl : l ∈ C) (hi : i ∈ C) (nal : ¬ SL χ st m a l) (nai : ¬ SL χ st m a i) (nli : ¬ SL χ st m l i)
    (w1 : l.1 ≤ a.1) (w2 : a.1 ≤ l.1 + LL - 1) (v1 : l.1 ≤ i.1) (v2 : i.1 ≤ l.1 + LL - 1) {qia qla qal qil q'il : ℕ}
    (cia : Col χ st m C i a qia) (cla : Col χ st m C l a qla) (cal : Col χ st m C a l qal) (cil : Col χ st m C i l qil) (c'il : Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) i l q'il) :
    ((qia = 1 ↔ qla = 1) → q'il = qil) ∧ (qia = 1 → qla ≠ 1 → (q'il = if qal = 0 then qil else if qil = 0 then qal else 0) ∧ (qal ≠ 0 → qil ≠ 0 → qil = qal + 1)) := by
  have hN := rem_pc hM χ hst hm2 hC ha
  have hC' := (h.lst.cp 1).2
  have hlN : l ∈ Rem χ st m C a := ⟨hl, nal⟩
  have hiN : i ∈ Rem χ st m C a := ⟨hi, nai⟩
  have nla : ¬ SL χ st m l a := fun h1 => nal (SL_symm hM χ hst h1)
  have hh := ho2 hM χ
  have hL := L_pos hM χ (m := m)
  have t1 := h.lst.lo 0
  have t2 := h.lst.hi 0
  rw [h.zero, zero_add] at t1 t2
  have hZi : i ∈ Wn χ m (Rem χ st m (Rem χ st m C a) l) l.1 := (mem_Wn χ).2 ⟨⟨hiN, nli⟩, v1, v2⟩
  have hsum := sumN χ hS hC ha hl nal cla cal
  obtain ⟨q, hq⟩ : ∃ q : ℤ × B → ℕ, ∀ x, x ∈ C → ¬ SL χ st m l x → Col χ st m C x l (q x) := by
    refine ⟨fun x => if h : ∃ n, Col χ st m C x l n then h.choose else 0, fun x hx hn => ?_⟩
    have hx := col_ex χ hS hC hl hx hn
    show Col χ st m C x l (dite _ _ _)
    rw [dif_pos hx]; exact hx.choose_spec
  obtain ⟨q', hq'⟩ : ∃ q : ℤ × B → ℕ, ∀ x, x ∈ ad χ st m (Rem χ st m C a) (e 1) → ¬ SL χ st m l x → Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) x l (q x) := by
    refine ⟨fun x => if h : ∃ n, Col χ st m (ad χ st m (Rem χ st m C a) (e 1)) x l n then h.choose else 0, fun x hx hn => ?_⟩
    have hx := col_ex χ hS hC' (.inl hlN) hx hn
    show Col χ st m _ x l (dite _ _ _)
    rw [dif_pos hx]; exact hx.choose_spec
  have eqa : q a = qal := col_un χ hS hC hl ha nla (hq a ha nla) cal
  have eqi : q i = qil := col_un χ hS hC hl hi nli (hq i hi nli) cil
  have eqi' : q' i = q'il := col_un χ hS hC' (.inl hlN) (.inl hiN) nli (hq' i (.inl hiN) nli) c'il
  obtain ⟨b, hb, b1, b2, hsg⟩ := signs hM χ hst hS hE hm2 hC ha h hl nal w1 w2
  have hsg := hsg q q' (fun x hx => hq x ((mem_Wn χ).1 hx).1.1 ((mem_Wn χ).1 hx).1.2) (fun x hx => hq' x ((mem_Wn χ).1 hx).1.1 ((mem_Wn χ).1 hx).1.2)
  rw [eqa] at hsg
  have hv : val qil = val q'il → q'il = qil := fun hv => by
    have c1 := val_cases qil
    have c2 := val_cases q'il
    by_cases q0 : qil = 0
    · rcases c1 with ⟨-, c⟩ | ⟨c, -⟩ | ⟨c, -⟩
      · rcases c2 with ⟨d, -⟩ | ⟨-, -, d⟩ | ⟨-, -, d⟩
        · omega
        · rw [c, d] at hv; norm_num at hv
        · rw [c, d] at hv; norm_num at hv
      · exact absurd q0 c
      · exact absurd q0 c
    · by_cases q0' : q'il = 0
      · rcases c2 with ⟨-, c⟩ | ⟨c, -⟩ | ⟨c, -⟩
        · rcases c1 with ⟨d, -⟩ | ⟨-, -, d⟩ | ⟨-, -, d⟩
          · exact absurd d q0
          · rw [c, d] at hv; norm_num at hv
          · rw [c, d] at hv; norm_num at hv
        · exact absurd q0' c
        · exact absurd q0' c
      · have s1 := tim hM χ hst hS hT hm2 hC hl hi nli v1 v2 cil q0
        have s2 := tim hM χ hst hS hT hm2 hC' (.inl hlN) (.inl hiN) nli v1 v2 c'il q0'
        have s3 : qil % 2 = q'il % 2 := by
          rcases c1 with ⟨d, -⟩ | ⟨-, d, d'⟩ | ⟨-, d, d'⟩ <;> rcases c2 with ⟨c, -⟩ | ⟨-, c, c'⟩ | ⟨-, c, c'⟩ <;> first | omega | (rw [c', d'] at hv; norm_num at hv)
        omega
  have hK : (e 1).1 ≤ l.1 + LL - 1 → (qia = 1 → K 0 i = 1 ∧ a.1 < i.1 ∧ i.1 < (e 1).1) ∧ (qia ≠ 1 → K 0 i = 0) := fun hA => by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨j, x', hj, h2, h3, h4⟩ := col_pos hM χ hst hS hm2 hC h ha hi nai cia (by omega)
      have j0 : j = 0 := by omega
      subst j0
      have r := rel_in hM χ hst h hj h4
      have r3 : x'.1 < (e 1).1 := r.2.2.1
      have e1 : i = x' := win_ne hM χ (s := l.1) ⟨v1, v2⟩ ⟨by omega, by omega⟩ h3
      rw [← e1] at h4 r r3
      exact ⟨(hE _ e hN h.lst 0 (K 0) (h.rel 0) i).resolve_left h4, r.2.2.2.1, r3⟩
    · by_contra h2
      exact h1 (col_un χ hS hC ha hi nai cia (col_of χ h (j := 0) (by omega) (SL_refl χ i) h2))
  have v0 : val 0 = 0 := by unfold val; exact ite_eq_left rfl
  have par : ∀ q : ℕ, val q = 0 → q = 0 := fun q h => by
    rcases val_cases q with ⟨c, -⟩ | ⟨-, -, c⟩ | ⟨-, -, c⟩
    · exact c
    · rw [c] at h; norm_num at h
    · rw [c] at h; norm_num at h
  have h00 : qal = 0 → (qia ≠ 1 ∨ qla ≠ 1) → q'il = qil := fun h3 _ => by
    refine hv ?_
    rw [h3, v0] at hsg
    rcases hsg with ⟨hA, hbe, s1, s2⟩ | ⟨hB, s1, s2⟩
    · have := s2 i hZi
      rwa [show val (q' b) = 0 by linarith, zero_mul, add_zero, eqi, eqi'] at this
    · obtain ⟨c, -, this⟩ := s2 i hZi
      have s3 : val (q' b) = 0 := by
        rcases mul_eq_zero.1 s1.symm with s4 | s4
        · exact absurd s4 (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
        · exact s4
      rwa [s3, zero_mul, add_zero, eqi, eqi'] at this
  constructor
  · intro hiff
    rcases hsg with ⟨hA, hbe, s1, s2⟩ | ⟨hB, s1, s2⟩
    · refine hv ?_
      have nla1 : qla ≠ 1 := fun h1 => excl_A hM χ hst hS hm2 hC ha h hl nal w1 hA (h1 ▸ cla)
      have := s2 i hZi
      rw [(hK hA).2 (fun h1 => nla1 (hiff.1 h1)), mul_zero, add_zero, eqi, eqi'] at this
      exact this
    · by_cases h1 : qia = 1
      · refine hv ?_
        obtain ⟨c, c0, this⟩ := s2 i hZi
        rwa [c0 (h1 ▸ cia), mul_zero, add_zero, eqi, eqi'] at this
      · have h2 : qla ≤ 1 := excl_B hM χ hst hS hm2 hC ha h hl nal w2 hB cla
        exact h00 (by have := fun h3 => h1 (hiff.2 h3); omega) (.inl h1)
  · intro h1 h2
    by_cases p0 : qal = 0
    · rw [ite_eq_left p0]
      exact ⟨h00 p0 (.inr h2), fun h => absurd p0 h⟩
    rw [ite_eq_right p0]
    rcases hsg with ⟨hA, hbe, s1, s2⟩ | ⟨hB, -, -⟩
    swap
    · have := excl_B hM χ hst hS hm2 hC ha h hl nal w2 hB cla
      omega
    obtain ⟨k1, k2, k3⟩ := (hK hA).1 h1
    have s3 := s2 i hZi
    rw [k1, mul_one, eqi, eqi', show val (q' b) = -val qal by linarith] at s3
    have ta := tim hM χ hst hS hT hm2 hC hl ha nla w1 w2 cal p0
    have hpos : (0 : ℤ) < χ.order := by omega
    have d1 : (a.1 - l.1) / χ.order ≤ (i.1 - l.1) / χ.order := Int.ediv_le_ediv hpos (by omega)
    have d2 : (i.1 - l.1) / χ.order ≤ (a.1 - l.1) / χ.order + 1 := by
      have := Int.ediv_le_ediv hpos (show i.1 - l.1 ≤ a.1 - l.1 + 1 * χ.order by omega)
      rwa [Int.add_mul_ediv_right _ _ hpos.ne'] at this
    by_cases q0 : qil = 0
    · rw [ite_eq_left q0]
      refine ⟨?_, fun _ h => absurd q0 h⟩
      rw [q0, v0] at s3
      have s4 : val q'il = val qal := by linarith
      have q0' : q'il ≠ 0 := fun h3 => p0 (par _ (by rw [← s4, h3, v0]))
      have ti := tim hM χ hst hS hT hm2 hC' (.inl hlN) (.inl hiN) nli v1 v2 c'il q0'
      have nle : ¬ SL χ st m (e 1) l := fun h1 => not_SL hM χ (by omega) hst hN (h.lst.cp 1) hlN (SL_symm hM χ hst h1)
      have nel : ¬ SL χ st m l (e 1) := fun h1 => not_SL hM χ (by omega) hst hN (h.lst.cp 1) hlN h1
      obtain ⟨n1, hn1⟩ := col_ex χ hS hC' (ad_self χ _) (.inl hlN) nle
      have hn2 := hq' (e 1) (ad_self χ _) nel
      have r1 := rule_i hM χ hst hS hm2 hC ha h hl nal cla hn1
      rw [ite_eq_right (by omega), ite_eq_right h2] at r1
      have r2 := sumN χ hS hC' (ad_self χ _) (.inl hlN) nle hn1 hn2
      have r3 := col_mono hM χ hst hS hm2 hC' (.inl hlN) (.inl hiN) (ad_self χ _) nli nel v1 k3.le hA c'il hn2 q0' (by omega)
      have r4 : q'il % 2 = qal % 2 := by
        rcases val_cases q'il with ⟨d, -⟩ | ⟨-, d, d'⟩ | ⟨-, d, d'⟩ <;> rcases val_cases qal with ⟨c, -⟩ | ⟨-, c, c'⟩ | ⟨-, c, c'⟩ <;> first | omega | (rw [c', d'] at s4; norm_num at s4)
      omega
    · rw [ite_eq_right q0]
      have ti := tim hM χ hst hS hT hm2 hC hl hi nli v1 v2 cil q0
      have r3 := col_mono hM χ hst hS hm2 hC hl ha hi nla nli w1 k2.le v2 cal cil p0 q0
      have r4 : q'il = 0 ∧ qil % 2 ≠ qal % 2 := by
        rcases val_cases qil with ⟨d, -⟩ | ⟨-, d, d'⟩ | ⟨-, d, d'⟩ <;> rcases val_cases qal with ⟨c, -⟩ | ⟨-, c, c'⟩ | ⟨-, c, c'⟩ <;> rcases val_cases q'il with ⟨b, b'⟩ | ⟨-, b, b'⟩ | ⟨-, b, b'⟩ <;>
          first | omega | (rw [b', c', d'] at s3; norm_num at s3)
      exact ⟨r4.1, fun _ _ => by omega⟩

end COLFAN

namespace COLFAN

open F1 F16 FUSSPL VIII11M FMSH OBCOL COLRULE

open FIVEFLIPS (Rem Add)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N C : Set (ℤ × B)} {z : B → ℤ × B} {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ}

theorem enu_ne (hz : Enu χ st m C z) {i j : B} (hij : i ≠ j) : ¬ SL χ st m (z i) (z j) := fun h => hij ((hz.2 (z j) (hz.1 j)).unique h (SL_refl χ _))

include hM hst in
theorem enu_next (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (hz : Enu χ st m C z) (a : B) (he : Lst χ st m (Rem χ st m C (z a)) e) :
    Enu χ st m (Add χ st m (Rem χ st m C (z a)) (e 1)) (Function.update z a (e 1)) := by
  have hN := rem_pc hM χ hst hm2 hC (hz.1 a)
  have hb := he.cp 1
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = a
    · subst hi; rw [Function.update_self]; exact ad_self χ _
    · rw [Function.update_of_ne hi]; exact .inl ⟨hz.1 i, enu_ne χ hz (Ne.symm hi)⟩
  · rintro b (h | h)
    · obtain ⟨i, h1, h2⟩ := hz.2 b h.1
      dsimp only at h1 h2
      have hi : i ≠ a := fun h3 => h.2 (h3 ▸ h1)
      refine ⟨i, by dsimp only; rwa [Function.update_of_ne hi], fun j hj => ?_⟩
      dsimp only at hj
      by_cases hja : j = a
      · subst hja; rw [Function.update_self] at hj
        exact absurd (SL_symm hM χ hst hj) (not_SL hM χ (by omega) hst hN hb h)
      · rw [Function.update_of_ne hja] at hj; exact h2 j hj
    · refine ⟨a, by dsimp only; rw [Function.update_self]; exact h, fun j hj => ?_⟩
      dsimp only at hj
      by_contra hja
      rw [Function.update_of_ne hja] at hj
      exact not_SL hM χ (by omega) hst hN hb (e := z j) ⟨hz.1 j, enu_ne χ hz (Ne.symm hja)⟩ (SL_trans hM χ hst hj (SL_symm hM χ hst h))

variable (hS : SUMN χ st m) (hE : COEF χ st m) (hT : TIMES χ st m)

include hS in
theorem tab_of (hC : IsCl χ st m C) (hz : Enu χ st m C z) {q : B → B → ℤ} (hq : CTab χ st m C z q) : Tab (m + 2) q := fun i j hij => by
  obtain ⟨n, h1, h2⟩ := hq i j hij
  obtain ⟨n', h1', h2'⟩ := hq j i hij.symm
  have := sumN χ hS hC (hz.1 j) (hz.1 i) (enu_ne χ hz hij.symm) h2 h2'
  omega

include hM hst hS hE hT in
theorem flip_fan (hm2 : 2 ≤ m) (hC : IsCl χ st m C) (hz : Enu χ st m C z) {q : B → B → ℤ} (hq : CTab χ st m C z q) (a : B) (he : Lst χ st m (Rem χ st m C (z a)) e) (h0 : e 0 = z a)
    {q' : B → B → ℤ} (hq' : CTab χ st m (Add χ st m (Rem χ st m C (z a)) (e 1)) (Function.update z a (e 1)) q') : Flip (m + 2) q q' a ∧ Shf q a := by
  choose K hK using he.rel
  have h : Chn χ st m C (z a) e K := ⟨he, h0, hK⟩
  have hC' := (he.cp 1).2
  have hz' := enu_next hM χ hst hm2 hC hz a he
  have tq := tab_of χ hS hC hz hq
  have tq' := tab_of χ hS hC' hz' hq'
  have key : ∀ i l, i ≠ a → l ≠ a → i ≠ l → ((q i a = 1 ↔ q l a = 1) → q' i l = q i l) ∧ (q i a = 1 → q l a ≠ 1 → (q' i l = if q a l = 0 then q i l else if q i l = 0 then q a l else 0) ∧ (q a l ≠ 0 → q i l ≠ 0 → q i l = q a l + 1)) := by
    intro i l hi hl hil
    obtain ⟨nia, a1, a2⟩ := hq i a hi
    obtain ⟨nla, b1, b2⟩ := hq l a hl
    obtain ⟨nal, c1, c2⟩ := hq a l hl.symm
    obtain ⟨nil, d1, d2⟩ := hq i l hil
    obtain ⟨n'il, f1, f2⟩ := hq' i l hil
    rw [Function.update_of_ne hi, Function.update_of_ne hl] at f2
    have sal := enu_ne χ hz hl.symm
    have sla := enu_ne χ hz hl
    have sai := enu_ne χ hz hi.symm
    have sli := enu_ne χ hz hil.symm
    obtain ⟨p, p1, p2⟩ := win_ex hM χ (m := m) (st := st) ((z a).1 - LL + 1) (z l)
    obtain ⟨p', p1', p2'⟩ := win_ex hM χ (m := m) (st := st) (shk χ st m p (z l)).1 (z i)
    have hl' := hC.1.sh _ (hz.1 l) p
    have hi' := hC.1.sh _ (hz.1 i) p'
    have u1 : ¬ SL χ st m (z a) (shk χ st m p (z l)) := fun h1 => sal (SL_trans hM χ hst h1 (SL_symm hM χ hst ⟨p, rfl⟩))
    have u2 : ¬ SL χ st m (z a) (shk χ st m p' (z i)) := fun h1 => sai (SL_trans hM χ hst h1 (SL_symm hM χ hst ⟨p', rfl⟩))
    have u3 : ¬ SL χ st m (shk χ st m p (z l)) (shk χ st m p' (z i)) := fun h1 => sli (SL_trans hM χ hst ⟨p, rfl⟩ (SL_trans hM χ hst h1 (SL_symm hM χ hst ⟨p', rfl⟩)))
    have u4 : ¬ SL χ st m (z l) (shk χ st m p' (z i)) := fun h1 => sli (SL_trans hM χ hst h1 (SL_symm hM χ hst ⟨p', rfl⟩))
    have hiN : shk χ st m p' (z i) ∈ Rem χ st m C (z a) := ⟨hi', u2⟩
    have hlN : z l ∈ Rem χ st m C (z a) := ⟨hz.1 l, sal⟩
    have := core hM χ hst hS hE hT hm2 hC (hz.1 a) h hl' hi' u1 u2 u3 (by omega) (by omega) p1' p2'
      (col_sh1 hM χ hst ⟨p', rfl⟩ a2) (col_sh1 hM χ hst ⟨p, rfl⟩ b2) (col_sh hM χ hst hS hm2 hC (hz.1 l) (hz.1 a) sla p c2)
      (col_sh hM χ hst hS hm2 hC (hz.1 l) hi' u4 p (col_sh1 hM χ hst ⟨p', rfl⟩ d2))
      (col_sh hM χ hst hS hm2 hC' (.inl hlN) (.inl hiN) u4 p (col_sh1 hM χ hst ⟨p', rfl⟩ f2))
    rw [a1, b1, c1, d1, f1]
    refine ⟨fun h1 => ?_, fun h1 h2 => ⟨?_, fun h3 h4 => ?_⟩⟩
    · rw [this.1 (by exact_mod_cast h1)]
    · rw [(this.2 (by exact_mod_cast h1) (by exact_mod_cast h2)).1]; push_cast; simp only [Nat.cast_eq_zero]
    · rw [(this.2 (by exact_mod_cast h1) (by exact_mod_cast h2)).2 (by exact_mod_cast h3) (by exact_mod_cast h4)]; push_cast; rfl
  refine ⟨⟨fun i hi => ?_, fun i l hi hl hil => (key i l hi hl hil).1, fun i l hi hl hil h1 h2 => ((key i l hi hl hil).2 h1 h2).1, fun i l hi hl hil _ _ => ?_⟩,
    fun i l hi hl hil h1 h2 => ((key i l hi hl hil).2 h1 h2).2⟩
  · obtain ⟨n, a1, a2⟩ := hq i a hi
    obtain ⟨n', b1, b2⟩ := hq' i a hi
    rw [Function.update_of_ne hi, Function.update_self] at b2
    have := rule_i hM χ hst hS hm2 hC (hz.1 a) h (hz.1 i) (enu_ne χ hz hi.symm) a2 b2
    rw [a1, b1, this]
    split_ifs <;> omega
  · have := (tq' i l hil).2.2
    split_ifs <;> omega

end COLFAN
