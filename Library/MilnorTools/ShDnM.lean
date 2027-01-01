/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LcESBridge

@[expose] public section

/-!
# The numbers of the flips over one and two time steps at the belt clusters

HAND PROOF. The belt cluster `J_s` has the places of the times `s` and `s + 1`, up to the shift by the period `L = mh + 2`.
(1) `add_rem`, `zero_wall`, `nxt_up`, `step_up`, `step_dn`: replace the place of a node at one of the two times by the place of its partner `h` steps later or earlier. No label of the cluster has a lift between the two times (`gap_up`, `gap_dn`). So this is a flip with nothing between, and all its numbers are `0`.
(2) `dn_pow`, `sh_dn_m`: `m` such steps down and one period up move the time by `mh + 2 - mh = 2`. The node is the same at the end, because the changes of the node cancel (`star_m`).
(3) `num_two`: the flip of a place of `J_s` to the place of the same node two steps later has the numbers `2 cos(π/m_el)` at the other places. Compare its relation with the relation of the belt (`BELTM.bc_num`).
(4) `num_lo`, `num_hi`: by induction on `r ≤ m` the same numbers hold after `r` steps of (1), because a step of (1) changes a vector only by its sign. `unitProof_F5` is the pair of the two statements.

FIDELITY. This is a support file. It states no printed result of the paper. It holds for each irreducible finite group and `m ≥ 1`.
-/


section

namespace FNUM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (WallC)

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `C` with the label of `b` replaced by the label of `q` -/
def Rpl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (b q : ℤ × B) : Set (ℤ × B) := Add χ st m (Rem χ st m C b) q

/-- **THE NODE `l` AT THE TIME `s`.** `J_s = Joint χ st m s ∅` has the places of the times `s`, `s + 1`; `b = (s, l)`; `dn^r b = (s - r h, *^r l)`; `D_r` = `J_s` with `b` replaced by `dn^r b`, `0 ≤ r ≤ m`.
`D_0 = J_s`, `D_m` = the joint with only `l` moved up to the time `s + 2`. `D_r` is the next flip of `D_(r+1)` at `dn^(r+1) b`, with all numbers 0. `D_m` is the next flip of `D_0` at `b`, with the number `2 cos(π / m_el)` at the label `(s + 1, e)` and 0 at the labels of the time `s`. -/
def NumLo (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (l : B) : Prop :=
  Rpl χ st m (Joint χ st m s ∅) (s, l) (s, l) = Joint χ st m s ∅ ∧
  Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[m] (s, l)) = Joint χ st m s {l} ∧
  (∀ r < m, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r + 1] (s, l))) (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ((dn χ st)^[r + 1] (s, l)) ((dn χ st)^[r] (s, l)) fun _ => 0) ∧
  ∃ c, WallC χ st m (Joint χ st m s ∅) (Joint χ st m s {l}) (s, l) (s + 2, l) c ∧ (∀ k, IsPl χ (s, k) → k ≠ l → c (s, k) = 0) ∧ ∀ e, IsPl χ (s + 1, e) → c (s + 1, e) = 2 * Real.cos (Real.pi / M e l)

/-- **THE NODE `l` AT THE TIME `s + 1`.** `b = (s + 1, l)`, `up^r b = (s + 1 + r h, *^r l)`, `E_r` = `J_s` with `b` replaced by `up^r b`, `0 ≤ r ≤ m`. `E_0 = J_s`; `E_(r+1)` is the next flip of `E_r` at `up^r b`, with all numbers 0; the label of `up^m b` is that of `(s - 1, l)`;
`E_0` is the next flip of `E_m` at `(s - 1, l)`, with the number `2 cos(π / m_kl)` at the label `(s, k)` and 0 at the labels of the time `s + 1`. -/
def NumHi (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (l : B) : Prop :=
  Rpl χ st m (Joint χ st m s ∅) (s + 1, l) (s + 1, l) = Joint χ st m s ∅ ∧
  SL χ st m ((up χ st)^[m] (s + 1, l)) (s - 1, l) ∧
  (∀ r < m, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r + 1] (s + 1, l))) ((up χ st)^[r] (s + 1, l)) ((up χ st)^[r + 1] (s + 1, l)) fun _ => 0) ∧
  ∃ c, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[m] (s + 1, l))) (Joint χ st m s ∅) (s - 1, l) (s + 1, l) c ∧ (∀ k, IsPl χ (s, k) → c (s, k) = 2 * Real.cos (Real.pi / M k l)) ∧ ∀ e, IsPl χ (s + 1, e) → e ≠ l → c (s + 1, e) = 0

end Defs

def UNIT_F5 : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ (s : ℤ) (l : B), (IsPl χ (s, l) → NumLo χ st m s l) ∧ (IsPl χ (s + 1, l) → NumHi χ st m s l)

end FNUM

end

section

namespace FNUM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (WallC)

section Pf

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C : Set (ℤ × B)} {b : ℤ × B}

local notation "LL" => Lp χ m

include hM hst in
/-- `C` with the label of `b` replaced by `b` is `C` -/
theorem add_rem (hC : IsPC χ st m C) (hb : b ∈ C) : Add χ st m (Rem χ st m C b) b = C := by
  ext x; constructor
  · rintro (h | ⟨k, rfl⟩); exacts [h.1, hC.sh b hb k]
  · intro h
    by_cases h1 : SL χ st m b x
    exacts [Or.inr h1, Or.inl ⟨h, h1⟩]

include hM hm hst in
/-- a wall whose two lifts have no lift of another label between them has all numbers 0 -/
theorem zero_wall {C C' : Set (ℤ × B)} {b b' : ℤ × B} {c : ℤ × B → ℝ} (h : WallC χ st m C C' b b' c) (h0 : ∀ e ∈ Rem χ st m C b, ¬ (b.1 < e.1 ∧ e.1 < b'.1)) : WallC χ st m C C' b b' fun _ => 0 := by
  have hz : ∀ e ∈ Wn χ m (Rem χ st m C b) b.1, c e = 0 := fun e he => by
    by_contra h1; exact h0 e ((mem_Wn χ).1 he).1 (h.bt e he h1)
  refine ⟨h.clu, h.mem, h.nx, h.eq, fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ h => absurd rfl h, ?_, ?_⟩
  · rw [h.dr]; exact Finset.sum_congr rfl fun e he => by rw [hz e he]
  · rw [h.lr]; exact Finset.sum_congr rfl fun e he => by rw [hz e he]

include hM hst in
/-- two lifts at a distance of at most `h`, with nothing between, differ by `up` -/
theorem nxt_up {N : Set (ℤ × B)} {b b' : ℤ × B} (h : Nxt χ st m N b b') (h0 : ∀ e ∈ N, ¬ (b.1 < e.1 ∧ e.1 < b'.1)) : b' = up χ st b := by
  obtain ⟨κ, h1, -, -, h4⟩ := h.rel
  have hk : κ = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun e he => h0 e (h1 e he).1 (h1 e he).2
  rw [hk, Finsupp.sum_zero_index] at h4
  have h5 : lv χ b' = lv χ (up χ st b) := by rw [lv_up hM χ hst]; exact eq_neg_of_add_eq_zero_right h4
  exact PERC.same hM χ h.pl' (up_pl' hM χ hst h.pl) h5 (by have := h.hi; show b'.1 ≤ b.1 + χ.order; omega) (by have := h.lo; have := PERC.two_h hM χ; show b.1 + χ.order ≤ b'.1 + χ.order + 1; omega)

include hM hm hst in
/-- **the previous flip, with nothing between**: `b` becomes `dn b`, all numbers 0 -/
theorem step_dn {C : Set (ℤ × B)} {q : ℤ × B} (hC : IsCl χ st m C) (hq : q ∈ C) (h0 : ∀ e ∈ Rem χ st m C q, ¬ (q.1 - χ.order < e.1 ∧ e.1 < q.1)) :
    WallC χ st m (Add χ st m (Rem χ st m C q) (dn χ st q)) C (dn χ st q) q fun _ => 0 := by
  obtain ⟨-, ⟨b₀, hb, -⟩⟩ := PERC.flips hM χ hm hst hC hq
  have hn : ∀ e ∈ Rem χ st m C q, ¬ (b₀.1 < e.1 ∧ e.1 < q.1) := fun e he h => h0 e he ⟨by have := hb.hi; omega, h.2⟩
  have e1 : b₀ = dn χ st q := by rw [nxt_up hM χ hst hb hn, dn_up hM χ hst]
  subst e1
  obtain ⟨c, hc⟩ := TUBE.prev_wall hM χ hm hst hC hq hb
  refine zero_wall hM χ hm hst hc fun e he => ?_
  exact hn e (by rwa [(TUBE.wc_facts hM χ hm hst hc).2.2.1])

include hM hm hst in
/-- **the next flip, with nothing between** -/
theorem step_up {C : Set (ℤ × B)} {q : ℤ × B} (hC : IsCl χ st m C) (hq : q ∈ C) (h0 : ∀ e ∈ Rem χ st m C q, ¬ (q.1 < e.1 ∧ e.1 < q.1 + χ.order)) :
    WallC χ st m C (Add χ st m (Rem χ st m C q) (up χ st q)) q (up χ st q) fun _ => 0 := by
  obtain ⟨⟨b₀, hb, -⟩, -⟩ := PERC.flips hM χ hm hst hC hq
  have hn : ∀ e ∈ Rem χ st m C q, ¬ (q.1 < e.1 ∧ e.1 < b₀.1) := fun e he h => h0 e he ⟨h.1, by have := hb.hi; omega⟩
  have e1 : b₀ = up χ st q := nxt_up hM χ hst hb hn
  subst e1
  obtain ⟨c, hc⟩ := TUBE.wallC_ex hM χ hm hst hC hq hb
  exact zero_wall hM χ hm hst hc hn

/-- the times of the lifts of the belt cluster -/
theorem joint_time {s : ℤ} {e : ℤ × B} (h : e ∈ Joint χ st m s ∅) : ∃ k : ℤ, e.1 = s + k * LL ∨ e.1 = s + 1 + k * LL := by
  obtain ⟨y, -, h2, k, rfl⟩ := h
  refine ⟨k, ?_⟩
  rw [sh_fst' χ]
  rcases h2 with h | h | h
  · right; rw [h]
  · left; rw [h.1]
  · exact absurd h.2 fun h => h

theorem place_mem {s : ℤ} (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {t : ℤ} {k : B} (h : IsPl χ (t, k)) (ht : t = s ∨ t = s + 1) : (t, k) ∈ Joint χ st m s ∅ :=
  ⟨_, h, by rcases ht with rfl | rfl; exacts [Or.inr (Or.inl ⟨rfl, fun h => h⟩), Or.inl rfl], ⟨0, (sh_zero' χ _).symm⟩⟩

include hM hm hst in
/-- **the numbers of a flip over two time steps** -/
theorem num_two {C C' : Set (ℤ × B)} {t : ℤ} {l : B} {c : ℤ × B → ℝ} (hl : IsPl χ (t, l)) (h : WallC χ st m C C' (t, l) (t + 2, l) c) (hN : ∀ e, IsPl χ (t + 1, e) → (t + 1, e) ∈ Rem χ st m C (t, l)) :
    (∀ e, IsPl χ (t + 1, e) → c (t + 1, e) = 2 * Real.cos (Real.pi / M e l)) ∧ ∀ e ∈ Wn χ m (Rem χ st m C (t, l)) t, e.1 ≠ t + 1 → c e = 0 := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have h2 : ∀ e ∈ Wn χ m (Rem χ st m C (t, l)) t, e.1 ≠ t + 1 → c e = 0 := fun e he hne => by
    by_contra h0
    have := h.bt e he h0
    dsimp only at this; omega
  refine ⟨fun e he => ?_, h2⟩
  obtain ⟨c₀, h1, h3⟩ := ODDEND.bc_ex hM χ hm t
  let c₁ : B → B → ℝ := fun e k => if k = l then (if IsPl χ (t + 1, e) then c (t + 1, e) else 0) else c₀ e k
  have hBC : ODDEND.BC χ t c₁ := by
    refine ⟨fun e k h' => ?_, fun k hk => ?_⟩
    · show (if k = l then _ else _) = _
      split_ifs; exacts [rfl, h1 e k h']
    · by_cases hkl : k = l
      · subst hkl
        have h5 : ∀ e, c₁ e k = if IsPl χ (t + 1, e) then c (t + 1, e) else 0 := fun e => if_pos rfl
        rw [show dv χ (t, k) + dv χ (t + 2, k) = _ from h.dr]
        simp only [h5]
        have hinj : Function.Injective fun e : B => ((t + 1, e) : ℤ × B) := fun a b h => congrArg Prod.snd h
        have hsub : (Finset.univ.filter fun e => IsPl χ (t + 1, e)).image (fun e : B => ((t + 1, e) : ℤ × B)) ⊆ Wn χ m (Rem χ st m C (t, k)) t := fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
          exact (mem_Wn χ).2 ⟨hN e (Finset.mem_filter.1 he).2, by dsimp only; omega, by dsimp only; omega⟩
        rw [← Finset.sum_subset hsub fun x hx hx' => ?_, Finset.sum_image fun a _ b _ h => hinj h, Finset.sum_filter]
        · exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
        · by_cases h6 : x.1 = t + 1
          · exfalso; refine hx' (Finset.mem_image.2 ⟨x.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [← h6]⟩)
            rw [← h6]; exact h.clu.1.pl x ((mem_Wn χ).1 hx).1.1
          · rw [h2 x hx h6, zero_smul]
      · have h5 : ∀ e, c₁ e k = c₀ e k := fun e => if_neg hkl
        simp only [h5]; exact h3 k hk
  have h4 := BELTM.bc_num hBC he hl
  have h5 : c₁ e l = c (t + 1, e) := by show (if l = l then _ else _) = _; rw [if_pos rfl, if_pos he]
  rw [← h5, h4]; rfl

end Pf

section Pf2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "LL" => Lp χ m

theorem dn_pow (r : ℕ) (x : ℤ × B) : (dn χ st)^[r] x = (x.1 - r * χ.order, st^[r] x.2) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; unfold dn; exact Prod.ext (by dsimp only; push_cast; ring) rfl

theorem up_pow (r : ℕ) (x : ℤ × B) : (up χ st)^[r] x = (x.1 + r * χ.order, st^[r] x.2) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; unfold up; exact Prod.ext (by dsimp only; push_cast; ring) rfl

include hM hst in
/-- `m` stars and the stars of one period cancel -/
theorem star_m (k : ℤ) (hk : k = 1 ∨ k = -1) (l : B) : (if Even ((m : ℤ) * k) then st^[m] l else st (st^[m] l)) = l := by
  have hi : Function.Involutive st := fun i => st_st hM χ hst i
  have he : Even ((m : ℤ) * k) ↔ Even m := by
    rcases hk with rfl | rfl
    · rw [mul_one]; exact Int.even_coe_nat m
    · rw [mul_neg_one, even_neg]; exact Int.even_coe_nat m
  by_cases h : Even m
  · rw [if_pos (he.2 h), hi.iterate_even h]; rfl
  · rw [if_neg fun h' => h (he.1 h'), hi.iterate_odd (Nat.not_even_iff_odd.1 h)]; exact hi l

include hM hst in
theorem sh_dn_m (x : ℤ × B) : shk χ st m 1 ((dn χ st)^[m] x) = (x.1 + 2, x.2) := by
  rw [dn_pow]; unfold shk
  exact Prod.ext (by dsimp only; ring) (star_m hM χ hst 1 (Or.inl rfl) x.2)

include hM hst in
theorem sh_up_m (x : ℤ × B) : shk χ st m (-1) ((up χ st)^[m] x) = (x.1 - 2, x.2) := by
  rw [up_pow]; unfold shk
  exact Prod.ext (by dsimp only; ring) (star_m hM χ hst (-1) (Or.inr rfl) x.2)

include hM hm in
/-- no lift of the belt cluster in the empty steps -/
theorem gap_dn {s : ℤ} {r : ℕ} (hr : r < m) {e : ℤ × B} (he : e ∈ Joint χ st m s ∅) : ¬ (s - r * χ.order - χ.order < e.1 ∧ e.1 < s - r * χ.order) := by
  obtain ⟨k, hk⟩ := joint_time χ he
  have hh := PERC.two_h hM χ
  have h1 : ((r : ℤ) + 1) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by omega)
  have h2 : (0 : ℤ) ≤ r * χ.order := by positivity
  have hL : LL = m * χ.order + 2 := rfl
  rintro ⟨a, b⟩
  have h3 : k ≤ -1 := by
    by_contra h
    have : 0 ≤ k * LL := mul_nonneg (by omega) (by rw [hL]; positivity)
    omega
  have h4 : k * LL ≤ -1 * LL := mul_le_mul_of_nonneg_right h3 (by rw [hL]; positivity)
  rw [add_mul] at h1; omega

include hM hm in
theorem gap_up {s : ℤ} {r : ℕ} (hr : r < m) {e : ℤ × B} (he : e ∈ Joint χ st m s ∅) : ¬ (s + 1 + r * χ.order < e.1 ∧ e.1 < s + 1 + r * χ.order + χ.order) := by
  obtain ⟨k, hk⟩ := joint_time χ he
  have hh := PERC.two_h hM χ
  have h1 : ((r : ℤ) + 1) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by omega)
  have h2 : (0 : ℤ) ≤ r * χ.order := by positivity
  have hL : LL = m * χ.order + 2 := rfl
  rintro ⟨a, b⟩
  have h3 : 1 ≤ k := by
    by_contra h
    have : k * LL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by rw [hL]; positivity)
    omega
  have h4 : 1 * LL ≤ k * LL := mul_le_mul_of_nonneg_right h3 (by rw [hL]; positivity)
  rw [add_mul] at h1; omega

include hM hm in
/-- two places of the belt times with one label are equal -/
theorem bt_ne {s : ℤ} {x y : ℤ × B} (hx : s - 1 ≤ x.1 ∧ x.1 ≤ s + 1) (hy : s - 1 ≤ y.1 ∧ y.1 ≤ s + 1) (h : SL χ st m x y) : x = y := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  exact win_ne hM χ (s := s - 1) (m := m) ⟨hx.1, by omega⟩ ⟨hy.1, by omega⟩ h

include hM hm hst in
theorem num_lo {s : ℤ} {l : B} (hl : IsPl χ (s, l)) : NumLo χ st m s l := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hJ : IsCl χ st m (Joint χ st m s ∅) := joint_cl hM χ hm hst s ∅
  have hbJ : (s, l) ∈ Joint χ st m s ∅ := place_mem χ hM hst hl (Or.inl rfl)
  have hD0 : Rpl χ st m (Joint χ st m s ∅) (s, l) (s, l) = Joint χ st m s ∅ := add_rem hM χ hst hJ.1 hbJ
  have key : ∀ r ≤ m, IsCl χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ∧ Rem χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ((dn χ st)^[r] (s, l)) = Rem χ st m (Joint χ st m s ∅) (s, l) := by
    intro r
    induction r with
    | zero => intro _; rw [Function.iterate_zero_apply, hD0]; exact ⟨hJ, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := step_dn hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
        rw [h2] at he; rw [dn_pow]; exact gap_dn hM χ hm (by omega) he.1
      have h4 := (TUBE.wc_facts hM χ hm hst h3).2.2.1
      rw [h2] at h3 h4
      rw [Function.iterate_succ_apply']
      exact ⟨h3.clu, h4.symm⟩
  have hw : ∀ r < m, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r + 1] (s, l))) (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ((dn χ st)^[r + 1] (s, l)) ((dn χ st)^[r] (s, l)) fun _ => 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := key r hr.le
    have h3 := step_dn hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
      rw [h2] at he; rw [dn_pow]; exact gap_dn hM χ hm hr he.1
    rw [h2] at h3; rw [Function.iterate_succ_apply']; exact h3
  have hDm : Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[m] (s, l)) = Add χ st m (Rem χ st m (Joint χ st m s ∅) (s, l)) (s + 2, l) := by
    rw [← sh_dn_m hM χ hst (m := m) (s, l)]; exact (TUBE.add_sh hM χ hst _ 1 _).symm
  have hcl := (key m le_rfl).1
  rw [hDm] at hcl
  have hl2 : IsPl χ (s + 2, l) := PERC.pl2 χ hl
  have hDJ : Add χ st m (Rem χ st m (Joint χ st m s ∅) (s, l)) (s + 2, l) = Joint χ st m s {l} := by
    refine hcl.eq_of_subset (joint_cl hM χ hm hst s {l}).1 ?_
    rintro x (⟨⟨y, h1, h2, h3⟩, h4⟩ | h)
    · refine ⟨y, h1, ?_, h3⟩
      rcases h2 with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨h.1, fun h5 => h4 ?_⟩)
        have : y = (s, l) := Prod.ext h.1 h5
        rw [← this]; exact h3
      · exact absurd h.2 fun h => h
    · exact ⟨_, hl2, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
  refine ⟨hD0, hDm.trans hDJ, hw, ?_⟩
  obtain ⟨⟨b', hb, -⟩, -⟩ := PERC.flips hM χ hm hst hJ hbJ
  have e1 : b' = (s + 2, l) := by
    rcases hb.gap (s + 2, l) hl2 hcl (by dsimp only; omega) hb.lo with h | h
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · exact h.symm
  subst e1
  obtain ⟨c, hc⟩ := TUBE.wallC_ex hM χ hm hst hJ hbJ hb
  rw [hDJ] at hc
  obtain ⟨n1, n2⟩ := num_two hM χ hm hst hl hc fun e he => ⟨place_mem χ hM hst he (Or.inr rfl), fun h => by
    have := congrArg Prod.fst (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h); dsimp only at this; omega⟩
  refine ⟨c, hc, fun k hk hkl => n2 _ ((mem_Wn χ).2 ⟨⟨place_mem χ hM hst hk (Or.inl rfl), fun h => ?_⟩, by dsimp only; omega, by dsimp only; omega⟩) (by dsimp only; omega), n1⟩
  exact hkl (congrArg Prod.snd (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h)).symm

include hM hm hst in
theorem num_hi {s : ℤ} {l : B} (hl : IsPl χ (s + 1, l)) : NumHi χ st m s l := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hJ : IsCl χ st m (Joint χ st m s ∅) := joint_cl hM χ hm hst s ∅
  have hbJ : (s + 1, l) ∈ Joint χ st m s ∅ := place_mem χ hM hst hl (Or.inr rfl)
  have hD0 : Rpl χ st m (Joint χ st m s ∅) (s + 1, l) (s + 1, l) = Joint χ st m s ∅ := add_rem hM χ hst hJ.1 hbJ
  have key : ∀ r ≤ m, IsCl χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) ∧ Rem χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) ((up χ st)^[r] (s + 1, l)) = Rem χ st m (Joint χ st m s ∅) (s + 1, l) := by
    intro r
    induction r with
    | zero => intro _; rw [Function.iterate_zero_apply, hD0]; exact ⟨hJ, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := step_up hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
        rw [h2] at he; rw [up_pow]; exact gap_up hM χ hm (by omega) he.1
      obtain ⟨h5, -, h4, -⟩ := TUBE.wc_facts hM χ hm hst h3
      rw [h2] at h4 h5
      rw [Function.iterate_succ_apply']
      exact ⟨h5, h4⟩
  have hw : ∀ r < m, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r + 1] (s + 1, l))) ((up χ st)^[r] (s + 1, l)) ((up χ st)^[r + 1] (s + 1, l)) fun _ => 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := key r hr.le
    have h3 := step_up hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
      rw [h2] at he; rw [up_pow]; exact gap_up hM χ hm hr he.1
    rw [h2] at h3; rw [Function.iterate_succ_apply']; exact h3
  have e0 : shk χ st m (-1) ((up χ st)^[m] (s + 1, l)) = (s - 1, l) := (sh_up_m hM χ hst (m := m) (s + 1, l)).trans (Prod.ext (by dsimp only; ring) rfl)
  have hDm : Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[m] (s + 1, l)) = Add χ st m (Rem χ st m (Joint χ st m s ∅) (s + 1, l)) (s - 1, l) := by
    rw [← e0]; exact (TUBE.add_sh hM χ hst _ (-1) _).symm
  have hcl := (key m le_rfl).1
  rw [hDm] at hcl
  have hl2 : IsPl χ (s - 1, l) := by
    unfold IsPl at hl ⊢; dsimp only at hl ⊢; rw [hl]; congr 1; rw [show (s - 1) % 2 = (s + 1) % 2 by omega]
  refine ⟨hD0, ⟨-1, e0.symm⟩, hw, ?_⟩
  rw [hDm]
  obtain ⟨-, ⟨b₀, hb, -⟩⟩ := PERC.flips hM χ hm hst hJ hbJ
  have e1 : b₀ = (s - 1, l) := by
    rcases hb.gap (s - 1, l) hl2 hcl (by have := hb.lo; dsimp only at this ⊢; omega) (by dsimp only; omega) with h | h
    · exact h.symm
    · have := congrArg Prod.fst h; dsimp only at this; omega
  subst e1
  obtain ⟨c, hc⟩ := TUBE.prev_wall hM χ hm hst hJ hbJ hb
  have hR := (TUBE.wc_facts hM χ hm hst hc).2.2.1
  have hc' : WallC χ st m (Add χ st m (Rem χ st m (Joint χ st m s ∅) (s + 1, l)) (s - 1, l)) (Joint χ st m s ∅) (s - 1, l) (s - 1 + 2, l) c := by rw [show s - 1 + 2 = s + 1 by ring]; exact hc
  obtain ⟨n1, n2⟩ := num_two hM χ hm hst hl2 hc' fun e he => by
    rw [← hR]; rw [show s - 1 + 1 = s by ring] at he ⊢
    exact ⟨place_mem χ hM hst he (Or.inl rfl), fun h => by
      have := congrArg Prod.fst (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h); dsimp only at this; omega⟩
  refine ⟨c, hc, fun k hk => ?_, fun e he hel => n2 _ ((mem_Wn χ).2 ⟨?_, by dsimp only; omega, by dsimp only; omega⟩) (by dsimp only; omega)⟩
  · have := n1 k (by rw [show s - 1 + 1 = s by ring]; exact hk)
    rwa [show s - 1 + 1 = s by ring] at this
  · rw [← hR]
    exact ⟨place_mem χ hM hst he (Or.inr rfl), fun h => hel (congrArg Prod.snd (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h)).symm⟩

end Pf2

theorem unitProof_F5 : UNIT_F5 := fun B W _ _ M _ _ cs hM χ m hm st hst s l => ⟨num_lo hM χ hm hst, num_hi hM χ hm hst⟩

end FNUM

end
