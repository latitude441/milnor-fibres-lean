/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeOfCone

@[expose] public section

/-!
# The next and the previous complement in an `m`-cluster

HAND PROOF. Let `C` be an `m`-cluster, given by the periodic set of its lifts, let `b` be a lift in
`C`, and let `N` be `C` without the lifts of the label of `b`. A lift `q` is a complement of `N` if
`N` with the lifts of the label of `q` is an `m`-cluster. An earlier theorem gives a next complement
`b₁` after `b` with a relation `d_b + c d_(b₁) = ∑ g_e d_e`, `c > 0`, over lifts `e` of `N` with
times between those of `b` and `b₁`, and a pairing `⟨d_b | l_(b₁)⟩ = -1/c`. In the same way there is
a previous complement (`next_ex`).

(1) `c = 1` (`c_one`): take the pairing of the relation with `l_(b₁)`. The right side is `0`,
because `e` and `b₁` are compatible, and `⟨d_(b₁) | l_(b₁)⟩ = 1`. So `-1/c + c = 0`.

(2) There is no other complement `q` at a time from `b` to `b₁` (`no_other`). Assume that there is
one. Split the relation at the time of `q` into two expressions of one vector `w`: `-d_b` plus the
terms before `q`, and `-c d_(b₁)` plus the terms after `q`, up to the sign. The pairings of `w` with
the vectors of `N` in one window after `q` are `0`, by the first or by the second expression, as
compatible lifts have the pairing `0` in this range. So `w` is a multiple of `d_q`. The first
expression gives `⟨w | l_q⟩ ≥ 0` and the second gives `⟨w | l_q⟩ ≤ 0`, so `w = 0`. Let `g` be the
product of the two class products; it satisfies `B(d_y, g l_x) = -⟨d_x | l_y⟩`. So by the first
expression `B(w, g l_b) = ⟨d_b | l_b⟩ = 1`. This is a contradiction.

(3) The coefficients `g_e` are not negative (`g_nonneg`). Two facets are linked if certain pairings
of their vectors have the right signs. A facet is linked with itself, and if the row of `b` in the
matrix between two linked facets is not negative, the facet with `b₁` in place of `b` is also linked
with the first one (`link_ex`, `next_link`). So the facet of `C` and the facet after the exchange
are linked. The matrix between them has `g_e` as entries, and the sign rule for linked facets gives
`g_e ≥ 0`.

`flip1` collects the three statements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FIVEFLIPS

open F1 F16 FUSSPL VIII11M

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `N = C - b`: the lifts of `C` that are not lifts of the `m`-label of `b`. -/
def Rem (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (b : ℤ × B) : Set (ℤ × B) := {x | x ∈ C ∧ ¬ SL χ st m b x}

/-- `N + q`: the lifts in `N` and the lifts of the `m`-label of `q`. -/
def Add (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (q : ℤ × B) : Set (ℤ × B) := N ∪ {x | SL χ st m q x}

structure IsNext (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b₁ : ℤ × B) (c : ℝ) (g : (ℤ × B) →₀ ℝ) : Prop where
  cpl : VIII11C.Cpl χ (VIII11J.om M) st m N b
  cpl₁ : VIII11C.Cpl χ (VIII11J.om M) st m N b₁
  lo : b.1 + 2 ≤ b₁.1
  hi : b₁.1 ≤ b.1 + χ.order
  pos : 0 < c
  sup : ∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1
  rel : c • dv χ b₁ = -dv χ b + g.sum fun e r => r • dv χ e
  brk : bk χ b b₁ = -1 / c

end Defs

section Stmt

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- PART ONE. `C` is an `m`-cluster, `b ∈ C` a lift, `N = C - b`. The clause MNEXT gives a next complement `b₁` and a previous complement `b₀`. For each `b₁`, `c`, `g` as in MNEXT:
(i) a complement `q` of `N` at a time in `[t_b, t_(b₁)]` is `b` or `b₁`; (ii) `c = 1`, so `d_b + d_(b₁) = ∑ c_e d_e` over lifts `e` of `N` with `t_b < t_e < t_(b₁)`; (iii) all `c_e ≥ 0`. -/
def FLIP1 : Prop :=
  ∀ C, IsCl χ st m C → ∀ b ∈ C,
    (∃ b₁ c g, IsNext χ st m (Rem χ st m C b) b b₁ c g) ∧ (∃ b₀ c g, IsNext χ st m (Rem χ st m C b) b₀ b c g) ∧
    ∀ b₁ c g, IsNext χ st m (Rem χ st m C b) b b₁ c g →
      (∀ q, VIII11C.Cpl χ (VIII11J.om M) st m (Rem χ st m C b) q → b.1 ≤ q.1 → q.1 ≤ b₁.1 → q = b ∨ q = b₁) ∧
      (c = 1 ∧ dv χ b + dv χ b₁ = g.sum fun e r => r • dv χ e) ∧
      ∀ e, 0 ≤ g e

end Stmt

/-- PART ONE for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2`. The map `st` is `i ↦ i*`, given by `F_h α_i = -α_{i*}`; it exists and is unique. -/
def UNIT_FIVEFLIPS1 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → FLIP1 cs χ st m

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Basic

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM in
theorem bk_np {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h0 : 1 ≤ y.1 - x.1) (h1 : y.1 - x.1 ≤ χ.order + 1) : bk χ x y ≤ 0 := by
  have h := FANPLACE.n2 cs χ hM (VIII11J.om_fw (cs := cs)) (x := x) (y := y) hx hy h0 h1
  rwa [VIII11J.dd_dv, VIII11J.ll_lv] at h

include hM hst in
theorem bk_nn {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h0 : χ.order + 1 ≤ y.1 - x.1) (h1 : y.1 - x.1 ≤ 2 * χ.order + 1) : 0 ≤ bk χ x y := by
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  have e : bk χ x y = -bk χ x (y.1 - χ.order, st y.2) := by
    have h := FANPLACE.ll_h cs χ hM (VIII11J.om_fw (cs := cs)) hst' (y.1 - χ.order, st y.2)
    rw [VIII11J.ll_lv] at h
    dsimp only at h
    rw [FANPLACE.st_inv cs hst', sub_add_cancel] at h
    unfold bk
    rw [show lv χ y = lv χ (y.1, y.2) from rfl, h, map_neg]
  rw [e]
  have h2 := bk_np hM χ hx (y := (y.1 - χ.order, st y.2)) (FANPLACE.pl_hb cs χ hM hst' hy) (by dsimp only; omega) (by dsimp only; omega)
  linarith

include hM in
theorem cp0 {C : Set (ℤ × B)} (hC : IsPC χ st m C) {x y : ℤ × B} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ LL - 1) : bk χ y x = 0 :=
  hC.cp x hx y hy (fun h => hne (SL_win hM χ h (by omega) (by omega))) x y (SL_refl χ x) (SL_refl χ y) h0 h1

theorem add_eq (N : Set (ℤ × B)) (q : ℤ × B) : (N ∪ Set.range fun k : ℤ => shk χ st m k q) = Add χ st m N q := by
  unfold Add SL; ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_setOf_eq, eq_comm]

include hM hst hm in
theorem cpl_iff (N : Set (ℤ × B)) (q : ℤ × B) : VIII11C.Cpl χ OM st m N q ↔ IsPl χ q ∧ IsCl χ st m (Add χ st m N q) := by
  unfold VIII11C.Cpl; rw [add_eq, VIII11J.mcl_cl hM χ hst hm]; rfl

theorem add_rem {C : Set (ℤ × B)} (hC : IsPC χ st m C) {b : ℤ × B} (hb : b ∈ C) : Add χ st m (Rem χ st m C b) b = C := by
  ext x; constructor
  · rintro (h | ⟨k, rfl⟩); exacts [h.1, hC.sh b hb k]
  · intro h; by_cases h' : SL χ st m b x; exacts [Or.inr h', Or.inl ⟨h, h'⟩]

include hM hst in
theorem rem_pc {C : Set (ℤ × B)} (hC : IsPC χ st m C) (b : ℤ × B) : IsPC χ st m (Rem χ st m C b) :=
  ⟨fun x hx => hC.pl x hx.1, fun x hx k => ⟨hC.sh x hx.1 k, fun h => hx.2 (SL_trans hM χ hst h (SL_symm hM χ hst ⟨k, rfl⟩))⟩, fun x hx y hy h => hC.cp x hx.1 y hy.1 h⟩

include hM hst in
theorem nin {C : Set (ℤ × B)} (hC : IsPC χ st m C) {b : ℤ × B} (hb : b ∈ C) {q : ℤ × B} (hq : IsCl χ st m (Add χ st m (Rem χ st m C b) q)) : q ∉ Rem χ st m C b := by
  intro h
  have hN := rem_pc hM χ hst hC b
  have e : Add χ st m (Rem χ st m C b) q = Rem χ st m C b := by
    unfold Add; exact Set.union_eq_left.2 (by rintro x ⟨k, rfl⟩; exact hN.sh q h k)
  rw [e] at hq
  exact (hq.2 hC (fun x hx => hx.1) hb).2 (SL_refl χ b)

theorem mem_add {N : Set (ℤ × B)} (q : ℤ × B) : q ∈ Add χ st m N q := Or.inr (SL_refl χ q)

theorem ip_sum' (S : Finset (ℤ × B)) (g : ℤ × B → ℝ) (v : V) : ip M (∑ e ∈ S, g e • dv χ e) v = ∑ e ∈ S, g e * ip M (dv χ e) v := by
  rw [map_sum, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun e _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

variable {C : Set (ℤ × B)} (hC : IsCl χ st m C) {b b₁ : ℤ × B} (hb : b ∈ C) {c : ℝ} {g : (ℤ × B) →₀ ℝ}

include hM hst hm hC hb in
/-- (ii): `c = 1` -/
theorem c_one (h : IsNext χ st m (Rem χ st m C b) b b₁ c g) : c = 1 := by
  have h1 := ((cpl_iff hM χ hm hst _ _).1 h.cpl₁).2
  have hn := nin hM χ hst hC.1 hb h1
  have hh : (χ.order : ℤ) < LL := by unfold Lp; nlinarith [ord_pos hM χ]
  have e := congrArg (fun v => ip M v (lv χ b₁)) h.rel
  simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, Finsupp.sum] at e
  rw [ip_sum' χ] at e
  have e1' : ip M (dv χ b₁) (lv χ b₁) = 1 := (e1 hM χ rfl).trans (if_pos rfl)
  have e2 : ip M (dv χ b) (lv χ b₁) = -1 / c := h.brk
  rw [e1', e2, Finset.sum_eq_zero, mul_one, add_zero] at e
  · have hc := h.pos
    have : c * c = 1 := by field_simp at e; nlinarith
    nlinarith
  · intro x hx
    obtain ⟨x1, x2, x3⟩ := h.sup x hx
    have : ip M (dv χ x) (lv χ b₁) = 0 := cp0 hM χ h1.1 (mem_add χ b₁) (Or.inl x1) (fun e => hn (e ▸ x1)) (by omega) (by have := h.hi; omega)
    rw [this, mul_zero]

include hM hst hm hC hb in
/-- (i): there is no other complement in the interval `[t_b, t_(b₁)]` -/
theorem no_other (h : IsNext χ st m (Rem χ st m C b) b b₁ c g) {q : ℤ × B} (hq : VIII11C.Cpl χ OM st m (Rem χ st m C b) q) (h0 : b.1 ≤ q.1) (h1 : q.1 ≤ b₁.1) :
    q = b ∨ q = b₁ := by
  by_contra hne
  obtain ⟨n1, n2⟩ := not_or.1 hne
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ hm hst _ _).1 h.cpl₁
  obtain ⟨pq, hQ⟩ := (cpl_iff hM χ hm hst _ _).1 hq
  have hqN := nin hM χ hst hC.1 hb hQ
  have hN₁ := nin hM χ hst hC.1 hb hC₁
  have hh : (χ.order : ℤ) + 1 < LL := by unfold Lp; nlinarith [ord_pos hM χ]
  have pb := hC.1.pl b hb
  have hhi := h.hi
  have hlo := h.lo
  have hbN : ∀ x ∈ Rem χ st m C b, x ≠ b := fun x hx e => hx.2 (by rw [e]; exact SL_refl χ b)
  let W : V := -dv χ b + ∑ e ∈ g.support.filter (fun e => e.1 < q.1), g e • dv χ e
  have w1 : W = -dv χ b + ∑ e ∈ g.support.filter (fun e => e.1 < q.1), g e • dv χ e := rfl
  have w2 : W = c • dv χ b₁ - ∑ e ∈ g.support.filter (fun e => ¬ e.1 < q.1), g e • dv χ e := by
    rw [h.rel, w1, Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not g.support (fun e => e.1 < q.1)]; abel
  have f1 : ∀ v : V, ip M W v = -ip M (dv χ b) v + ∑ e ∈ g.support.filter (fun e => e.1 < q.1), g e * ip M (dv χ e) v := fun v => by
    rw [w1, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, ip_sum' χ]
  have f2 : ∀ v : V, ip M W v = c * ip M (dv χ b₁) v - ∑ e ∈ g.support.filter (fun e => ¬ e.1 < q.1), g e * ip M (dv χ e) v := fun v => by
    rw [w2, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ip_sum' χ]
  have key : ∀ a ∈ Rem χ st m C b, q.1 ≤ a.1 → a.1 ≤ q.1 + LL - 1 → ip M W (lv χ a) = 0 := fun a ha a0 a1 => by
    by_cases hT : a.1 ≤ b.1 + LL - 1
    · have z1 : ip M (dv χ b) (lv χ a) = 0 := cp0 hM χ hC.1 ha.1 hb (hbN a ha) (by omega) (by omega)
      rw [f1, z1, Finset.sum_eq_zero, neg_zero, add_zero]
      intro e he
      obtain ⟨he, het⟩ := Finset.mem_filter.1 he
      obtain ⟨x1, x2, x3⟩ := h.sup e he
      have : ip M (dv χ e) (lv χ a) = 0 := cp0 hM χ hC.1 ha.1 x1.1 (fun e' => by rw [e'] at a0; omega) (by omega) (by omega)
      rw [this, mul_zero]
    · have z1 : ip M (dv χ b₁) (lv χ a) = 0 := cp0 hM χ hC₁.1 (Or.inl ha) (mem_add χ b₁) (fun e => hN₁ (e ▸ ha)) (by omega) (by omega)
      rw [f2, z1, Finset.sum_eq_zero, mul_zero, sub_zero]
      intro e he
      obtain ⟨he, het⟩ := Finset.mem_filter.1 he
      obtain ⟨x1, x2, x3⟩ := h.sup e he
      have : ip M (dv χ e) (lv χ a) = 0 := cp0 hM χ hC.1 ha.1 x1.1 (fun e' => by rw [e'] at hT; omega) (by omega) (by omega)
      rw [this, mul_zero]
  have hW : W = ip M W (lv χ q) • dv χ q := by
    refine ip_ext cs fun w => ?_
    obtain ⟨k, hk⟩ := l_span hM χ hm hst hQ q.1 w
    rw [hk, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    congr 1
    rcases a1 with a1 | a1
    · rw [key a a1 a2 a3, show ip M (dv χ q) (lv χ a) = 0 from cp0 hM χ hQ.1 (Or.inl a1) (mem_add χ q) (fun e => hqN (e ▸ a1)) (by omega) (by omega), mul_zero]
    · rw [← SL_win hM χ a1 (by omega) (by omega), show ip M (dv χ q) (lv χ q) = 1 from (e1 hM χ rfl).trans (if_pos rfl), mul_one]
  have m1 : 0 ≤ ip M W (lv χ q) := by
    rw [f1, Finset.sum_eq_zero, add_zero]
    · rcases eq_or_lt_of_le h0 with h2 | h2
      · rw [show ip M (dv χ b) (lv χ q) = 0 by have := e1 hM χ (x := q) (y := b) h2.symm; rwa [if_neg (Ne.symm n1)] at this, neg_zero]
      · have : ip M (dv χ b) (lv χ q) ≤ 0 := bk_np hM χ pb pq (by omega) (by omega)
        linarith
    · intro e he
      obtain ⟨he, het⟩ := Finset.mem_filter.1 he
      obtain ⟨x1, x2, x3⟩ := h.sup e he
      have : ip M (dv χ e) (lv χ q) = 0 := cp0 hM χ hQ.1 (mem_add χ q) (Or.inl x1) (fun e' => hqN (e' ▸ x1)) (by omega) (by omega)
      rw [this, mul_zero]
  have m2 : ip M W (lv χ q) ≤ 0 := by
    have h2 : ip M W (ρ cs gg (lv χ q)) = -ip M W (lv χ q) := by
      conv_lhs => rw [hW]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, e3 hM χ pq pq, e1 hM χ (x := q) (y := q) rfl, if_pos rfl]; ring
    rw [f2, Finset.sum_eq_zero, sub_zero, e3 hM χ pq p1] at h2
    · have hc := h.pos
      have : bk χ q b₁ ≤ 0 := by
        rcases eq_or_lt_of_le h1 with h3 | h3
        · rw [e1 hM χ h3.symm, if_neg n2]
        · exact bk_np hM χ pq p1 (by omega) (by omega)
      nlinarith
    · intro e he
      obtain ⟨he, het⟩ := Finset.mem_filter.1 he
      obtain ⟨x1, x2, x3⟩ := h.sup e he
      rw [e3 hM χ pq (hC.1.pl e x1.1), cp0 hM χ hQ.1 (Or.inl x1) (mem_add χ q) (fun e' => hqN (e' ▸ x1)) (by omega) (by omega), neg_zero, mul_zero]
  have h0' : W = 0 := by rw [hW, le_antisymm m2 m1, zero_smul]
  have h3 := f1 (ρ cs gg (lv χ b))
  rw [h0', map_zero, LinearMap.zero_apply, e3 hM χ pb pb, e1 hM χ (x := b) (y := b) rfl, if_pos rfl, Finset.sum_eq_zero] at h3
  · norm_num at h3
  · intro e he
    obtain ⟨he, het⟩ := Finset.mem_filter.1 he
    obtain ⟨x1, x2, x3⟩ := h.sup e he
    rw [e3 hM χ pb (hC.1.pl e x1.1), cp0 hM χ hC.1 x1.1 hb (hbN e x1) (by omega) (by omega), neg_zero, mul_zero]

end Basic

section Link

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G K : ℤ × B → ℤ × B → ℝ}

include hM hst in
/-- a vertex of a facet does not depend on the lift -/
theorem vtx_lift (hA : Fct χ st m C y f A) {a : ℤ × B} (ha : a ∈ C) (k : ℤ) : cl χ st m (shk χ st m k a) (y (shk χ st m k a)) = cl χ st m a (y a) := by
  rw [tw_all hM χ hst hA.clu.1 hA.tw ha, cl_sh hM χ hst]

include hM hst in
/-- twisted vectors that agree at the lifts in one window agree -/
theorem vec_agree {E C D : Set (ℤ × B)} (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hy : Tws χ st m C y) (hy' : Tws χ st m D y') (hEC : E ⊆ C) (hED : E ⊆ D)
    (hE : ∀ x ∈ E, ∀ k : ℤ, shk χ st m k x ∈ E) (s : ℤ) (h : ∀ a ∈ E, s ≤ a.1 → a.1 ≤ s + LL - 1 → y a = y' a) : ∀ a ∈ E, y a = y' a := by
  intro a ha
  obtain ⟨k, h1, h2⟩ := win_ex hM χ (st := st) (m := m) s a
  have h3 := h _ (hE a ha k) h1 h2
  have e : shk χ st m (-k) (shk χ st m k a) = a := by rw [sh_sh' hM χ hst, neg_add_cancel, sh_zero']
  rw [← e, tw_all hM χ hst hC hy (hEC (hE a ha k)), tw_all hM χ hst hD hy' (hED (hE a ha k)), h3]

/-- Lemma 11.7 (3) for the vectors -/
theorem K_vec (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) {a : ℤ × B} (ha : a ∈ C) :
    y a = ∑ b ∈ Wn χ m D a.1, K b a • y' b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  have e := K_inv χ hM hm2 hA.clu.1 hA'.clu.1 (lk_ml1 hM χ hm hst hA hA' h) hG hK ha
  have e2 := congrArg (Finsupp.linearCombination ℝ y) e
  rw [Finsupp.linearCombination_single, one_smul, map_sum] at e2
  rw [e2]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, G_vec hM χ hm hst hA hA' h hG ((mem_Wn χ).1 hb).1]
  congr 1
  unfold tb
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul, Finsupp.linearCombination_single, one_smul]

include hM in
/-- the coefficients at the lifts in one window are unique -/
theorem uniq_exp {s : ℤ} (hD : IsPC χ st m D) {u v : ℤ × B → ℝ} (h : ∑ x ∈ Wn χ m D s, u x • dv χ x = ∑ x ∈ Wn χ m D s, v x • dv χ x) : ∀ x ∈ Wn χ m D s, u x = v x := by
  intro x hx
  have := d_zero hM χ (Wn_Cmp hM χ hD s) (fun x => u x - v x) (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) x hx
  exact sub_eq_zero.1 this

/-- THE LINKING LEMMA. `(A, A')` is linked, `b ∈ D`, `q` is a complement of `D - b` near `b`, `l_b + l_q = ∑ g_e l_e` with `e` between `b` and `q`. If `⟨a | q⟩ = 0` for `a ∈ C` with
`h + 1 ≤ t_q - t_a ≤ L - 1` and only the lift `b` of its label occurs in the expansion of `d_a` for `0 ≤ t_q - t_a ≤ L - 1`, then the facet over `D - b + q` with the old vectors at `D - b` is linked with `A`. -/
theorem link_ex (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) {b q : ℤ × B} (hb : b ∈ D)
    (hq : IsCl χ st m (Add χ st m (Rem χ st m D b) q)) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) {S : Finset (ℤ × B)} {g : ℤ × B → ℝ}
    (hS : ∀ e ∈ S, e ∈ Rem χ st m D b ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) (rel : lv χ b + lv χ q = ∑ e ∈ S, g e • lv χ e)
    (H1 : ∀ a ∈ C, χ.order + 1 ≤ q.1 - a.1 → q.1 - a.1 ≤ LL - 1 → bk χ a q = 0)
    (H2 : ∀ a ∈ C, 0 ≤ q.1 - a.1 → q.1 - a.1 ≤ LL - 1 → ∀ x ∈ Wn χ m D a.1, SL χ st m b x → K x a ≠ 0 → x = b) :
    ∃ y₁ f₁ A₁, Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ q = (∑ e ∈ S, g e • y' e) - y' b ∧
      Linked χ st m A A₁ := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hD := hA'.clu.1
  have hN := rem_pc hM χ hst hD b
  set s := min b.1 q.1 with hs
  have hs1 : s ≤ b.1 ∧ s ≤ q.1 ∧ b.1 ≤ s + χ.order ∧ q.1 ≤ s + χ.order := by omega
  have hmx : max b.1 q.1 ≤ s + χ.order := by omega
  obtain ⟨y₁, f₁, hB, hf⟩ := fct_ex hM χ hm hst hq (f' s) s
  have hyN : ∀ e ∈ Rem χ st m D b, y₁ e = y' e := by
    refine vec_agree hM χ hst hq.1 hD hB.tw hA'.tw (fun x hx => Or.inl hx) (fun x hx => hx.1) (fun x hx k => hN.sh x hx k) s fun a ha h1 h2 => ?_
    rw [hB.el s a ((mem_Wn χ).2 ⟨Or.inl ha, h1, h2⟩), hf, hA'.el s a ((mem_Wn χ).2 ⟨ha.1, h1, h2⟩)]
  have hyq : y' b + y₁ q = ∑ e ∈ S, g e • y₁ e := by
    rw [hB.el s q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩), hf, hA'.el s b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩), ← map_add, rel, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨e1, e2, e3⟩ := hS e he
    rw [map_smul, hB.el s e ((mem_Wn χ).2 ⟨Or.inl e1, by omega, by omega⟩), hf]
  refine ⟨y₁, f₁, _, hB, hyN, ?_, ?_⟩
  · rw [eq_sub_iff_add_eq', hyq]
    exact Finset.sum_congr rfl fun e he => by rw [hyN e (hS e he).1]
  intro v hv v' hv'
  obtain ⟨x, hx, rfl⟩ := (hB.vec v').1 hv'
  rcases hx with hx | ⟨k, rfl⟩
  · rw [hyN x hx]; exact h v hv _ ((hA'.vec _).2 ⟨x, hx.1, rfl⟩)
  rw [vtx_lift hM χ hst hB (mem_add χ q)]
  obtain ⟨a₀, ha₀, rfl⟩ := (hA.vec v).1 hv
  obtain ⟨j, j1, j2⟩ := win_ex hM χ (st := st) (m := m) (q.1 - LL + 1) a₀
  have ha := hA.clu.1.sh a₀ ha₀ j
  rw [← vtx_lift hM χ hst hA ha₀ j]
  generalize shk χ st m j a₀ = a at ha j1 j2
  refine (LkV_iff hM χ hm hst (hA.clu.1.pl a ha) (hq.1.pl q (mem_add χ q)) (by omega) (by omega) _ _).2 ⟨f₁ a.1, ?_, ?_, ?_⟩
  · have e1 := d_to_l hM χ hm hst (hA.clu.1.pl a ha) (S := Wn χ m D a.1) (fun x hx => hD.pl x ((mem_Wn χ).1 hx).1) (fun x => K x a) (hK a ha)
    rw [K_vec χ hM hm2 hst hA hA' h hK ha, e1, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul]
    by_cases h0 : K x a = 0
    · rw [h0, zero_smul, zero_smul]
    congr 1
    obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 hx
    by_cases hxb : SL χ st m b x
    · obtain rfl := H2 a ha (by omega) (by omega) x hx hxb h0
      have e2 : lv χ x = (∑ e ∈ S, g e • lv χ e) - lv χ q := by rw [← rel]; abel
      have e3 : y' x = (∑ e ∈ S, g e • y₁ e) - y₁ q := by rw [← hyq]; abel
      rw [e2, e3, map_sub, map_sum, hB.el a.1 q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩)]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨p1, p2, p3⟩ := hS e he
      rw [map_smul, hB.el a.1 e ((mem_Wn χ).2 ⟨Or.inl p1, by omega, by omega⟩)]
    · rw [← hyN x ⟨x1, hxb⟩, hB.el a.1 x ((mem_Wn χ).2 ⟨Or.inl ⟨x1, hxb⟩, x2, x3⟩)]
  · exact hB.el a.1 q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩)
  · by_cases h2 : q.1 - a.1 ≤ χ.order
    · exact Or.inl h2
    · exact Or.inr (H1 a ha (by omega) (by omega))

end Link

section Sides

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G K : ℤ × B → ℤ × B → ℝ}

variable {b b₀ b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

/-- the relation for the vectors `l` -/
theorem rel_l (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {N : Set (ℤ × B)}
    (hN : ∀ x ∈ N, IsPl χ x) (pb : IsPl χ b) (p1 : IsPl χ b₁) (h : IsNext χ st m N b b₁ 1 g) : lv χ b + lv χ b₁ = ∑ e ∈ g.support, g e • lv χ e := by
  refine gam_inj hM χ hm hst ?_
  have e : dv χ b + dv χ b₁ = ∑ e ∈ g.support, g e • dv χ e := by
    have := h.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel
  rw [dl hM χ pb, dl hM χ p1] at e
  rw [map_add, map_sum]
  rw [show lv χ b + lv χ b₁ - (ρ cs gg (lv χ b) + ρ cs gg (lv χ b₁)) = lv χ b - ρ cs gg (lv χ b) + (lv χ b₁ - ρ cs gg (lv χ b₁)) by abel, e, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x hx => by rw [dl hM χ (hN x (h.sup x hx).1), map_smul, smul_sub]

/-- If the row of `b` is `≥ 0`, the facet with the next complement is linked with `A`. -/
theorem next_link (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) (hb : b ∈ D)
    (hn : IsNext χ st m (Rem χ st m D b) b b₁ c g) (hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ LL - 1 → 0 ≤ K b a) :
    ∃ y₁ f₁ A₁, Fct χ st m (Add χ st m (Rem χ st m D b) b₁) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y' e) - y' b ∧
      Linked χ st m A A₁ := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hD := hA'.clu.1
  obtain rfl := c_one hM χ hm hst hA'.clu hb hn
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  have hnN := nin hM χ hst hD hb hC₁
  have hlo := hn.lo
  have hhi := hn.hi
  have hml := lk_ml1 hM χ hm hst hA hA' h
  refine link_ex χ hM hm2 hst hA hA' h hK hb hC₁ hhi (by omega) (fun e he => ?_) (rel_l χ hM hm hst (N := Rem χ st m D b) (fun x hx => hD.pl x hx.1) (hD.pl b hb) p1 hn) (fun a ha h1 h2 => ?_)
    fun a ha h1 h2 x hx hs h0 => ?_
  · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1, by omega, by omega⟩
  · have ex : bk χ a b₁ = ∑ x ∈ Wn χ m D a.1, K x a * ip M (dv χ x) (lv χ b₁) := by
      unfold bk; rw [hK a ha, ip_sum' χ]
    have key : ∀ x ∈ Wn χ m D a.1, K x a * ip M (dv χ x) (lv χ b₁) = 0 ∨ (x = b ∧ 0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ χ.order) := fun x hx => by
      obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 hx
      by_cases h0 : K x a = 0
      · left; rw [h0, zero_mul]
      have hr := K_rng hM χ hD hml hK ha hx h0
      by_cases hs : SL χ st m b x
      · have := SL_win hM χ hs (by omega) (by omega)
        subst this; exact Or.inr ⟨rfl, hr⟩
      · left
        rw [show ip M (dv χ x) (lv χ b₁) = 0 from cp0 hM χ hC₁.1 (mem_add χ b₁) (Or.inl ⟨x1, hs⟩) (fun e => hnN (e ▸ ⟨x1, hs⟩)) (by omega) (by omega), mul_zero]
    by_cases hd : b₁.1 - a.1 ≤ 2 * χ.order + 1
    · refine le_antisymm ?_ (bk_nn hM χ hst (hA.clu.1.pl a ha) p1 h1 hd)
      rw [ex]
      refine Finset.sum_nonpos fun x hx => ?_
      rcases key x hx with h3 | ⟨rfl, h3, h4⟩
      · exact h3.le
      · have e1 : ip M (dv χ x) (lv χ b₁) = -1 := by have := hn.brk; rw [div_one] at this; exact this
        have := hr a ha h3 (by omega)
        rw [e1]; linarith
    · rw [ex]
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases key x hx with h3 | ⟨rfl, h3, h4⟩
      · exact h3
      · omega
  · have hr := K_rng hM χ hD hml hK ha hx h0
    exact (SL_win hM χ hs (by omega) (by omega)).symm

end Sides

section One

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

variable {C : Set (ℤ × B)} {b b₀ b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

theorem K_same (hM : IsIrreducible M) (hC : IsPC χ st m C) {K : ℤ × B → ℤ × B → ℝ} (hK : IsK χ m C C K) {a : ℤ × B} (ha : a ∈ C) : ∀ x ∈ Wn χ m C a.1, K x a = if x = a then 1 else 0 := by
  classical
  have hL := L_pos hM χ (m := m)
  exact uniq_exp hM χ hC (by rw [← hK a ha]; simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' _ _ _, if_pos ((mem_Wn χ).2 ⟨ha, le_rfl, by omega⟩)])

/-- (iii) -/
theorem g_nonneg (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsCl χ st m C) (hb : b ∈ C) (hn : IsNext χ st m (Rem χ st m C b) b b₁ c g) : ∀ e, 0 ≤ g e := by
  classical
  intro e
  by_cases he : e ∈ g.support
  swap
  · exact (Finsupp.notMem_support_iff.1 he).ge
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have hlo := hn.lo
  have hhi := hn.hi
  obtain rfl := c_one hM χ hm hst hC hb hn
  obtain ⟨y, f, hA, -⟩ := fct_ex hM χ hm hst hC 1 0
  have hl := lk_self hM χ hm hst hA
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hC C
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  have hnN := nin hM χ hst hC.1 hb hC₁
  have hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ LL - 1 → 0 ≤ K b a := fun a ha h1 h2 => by
    rw [K_same χ hM hC.1 hK ha b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)]; split_ifs <;> norm_num
  obtain ⟨y₁, f₁, A₁, hB, -, -, hl₁⟩ := next_link χ hM hm2 hst hA hA hl hK hb hn hr
  obtain ⟨K₁, hK₁⟩ := K_ex hM χ hm hst hB.clu C
  obtain ⟨e1, e2, e3⟩ := hn.sup e he
  have heW : e ∈ Wn χ m (Add χ st m (Rem χ st m C b) b₁) e.1 := (mem_Wn χ).2 ⟨Or.inl e1, le_rfl, by omega⟩
  have k1 : K₁ e e = 1 := by
    have := uniq_exp hM χ hC₁.1 (s := e.1) (u := fun x => K₁ x e) (v := fun x => if x = e then 1 else 0)
      (by rw [← hK₁ e e1.1]; simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' _ _ _, if_pos heW]) e heW
    simpa using this
  have k2 : K₁ e b = g e := by
    have hbW : b₁ ∈ Wn χ m (Add χ st m (Rem χ st m C b) b₁) b.1 := (mem_Wn χ).2 ⟨mem_add χ b₁, by omega, by omega⟩
    have := uniq_exp hM χ hC₁.1 (s := b.1) (u := fun x => K₁ x b) (v := fun x => g x + if x = b₁ then -1 else 0)
      (by
        rw [← hK₁ b hb]; simp only [add_smul, ite_smul, neg_one_smul, zero_smul, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' _ _ _, if_pos hbW]
        have h1 : ∑ x ∈ Wn χ m (Add χ st m (Rem χ st m C b) b₁) b.1, g x • dv χ x = g.sum fun e r => r • dv χ e := by
          refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_).symm
          · obtain ⟨x1, x2, x3⟩ := hn.sup x hx; exact (mem_Wn χ).2 ⟨Or.inl x1, by omega, by omega⟩
          · rw [Finsupp.notMem_support_iff.1 hx, zero_smul]
        have h2 := hn.rel
        rw [one_smul] at h2
        rw [h1, h2]; abel) e ((mem_Wn χ).2 ⟨Or.inl e1, by omega, by omega⟩)
    have hne : e ≠ b₁ := fun h => hnN (h ▸ e1)
    simpa only [if_neg hne, add_zero] using this
  rcases K_row χ hM hm2 hst hA hB hl₁ hK₁ (b := e) (Or.inl e1) with h | h
  · rw [← k2]; exact h b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)
  · have := h e ((mem_Wn χ).2 ⟨e1.1, by omega, by omega⟩)
    rw [k1] at this; norm_num at this

theorem rem_card (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hC : IsCl χ st m C) (hb : b ∈ C) :
    {x ∈ Rem χ st m C b | 0 ≤ x.1 ∧ x.1 < VIII11C.per χ m}.ncard + 1 = Fintype.card B := by
  classical
  obtain ⟨k, k1, k2⟩ := win_ex hM χ (st := st) (m := m) 0 b
  have hbW : shk χ st m k b ∈ Wn χ m C 0 := (mem_Wn χ).2 ⟨hC.1.sh b hb k, k1, k2⟩
  have e : {x ∈ Rem χ st m C b | 0 ≤ x.1 ∧ x.1 < VIII11C.per χ m} = ((Wn χ m C 0).erase (shk χ st m k b) : Finset (ℤ × B)) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_erase, mem_Wn]
    have hp : VIII11C.per χ m = LL := rfl
    constructor
    · rintro ⟨⟨x1, x2⟩, x3, x4⟩; exact ⟨fun e => x2 ⟨k, e⟩, x1, x3, by omega⟩
    · rintro ⟨x1, x2, x3, x4⟩
      exact ⟨⟨x2, fun h => x1 (win_ne hM χ (s := 0) ⟨x3, x4⟩ ⟨k1, k2⟩ (SL_trans hM χ hst (SL_symm hM χ hst h) ⟨k, rfl⟩))⟩, x3, by omega⟩
  rw [e, Set.ncard_coe_finset, Finset.card_erase_of_mem hbW, cl_card hM χ hm hst hC 0]
  have : 0 < Fintype.card B := by rw [← cl_card hM χ hm hst hC 0]; exact Finset.card_pos.2 ⟨_, hbW⟩
  omega

/-- the clause MNEXT for `N = C - b`: the next and the previous complement exist -/
theorem next_ex (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hC : IsCl χ st m C) (hb : b ∈ C) :
    (∃ b₁ c g, IsNext χ st m (Rem χ st m C b) b b₁ c g) ∧ ∃ b₀ c g, IsNext χ st m (Rem χ st m C b) b₀ b c g := by
  have hm : 1 ≤ m := by omega
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨-, -, -, -, hX, -⟩ := VIII11C.unitProof_VIII11C B W M cs hM χ OM (VIII11J.om_fw (cs := cs)) st hst' m hm2
  obtain ⟨F, h1, h2⟩ := hX (Rem χ st m C b) ((VIII11J.comp_pc hM χ hst hm _).2 (rem_pc hM χ hst hC.1 b)) (rem_card χ hM hm hst hC hb)
  have cb : VIII11C.Cpl χ OM st m (Rem χ st m C b) b := (cpl_iff hM χ hm hst _ _).2 ⟨hC.1.pl b hb, by rw [add_rem χ hC.1 hb]; exact hC⟩
  have key : ∀ q, VIII11C.Cpl χ OM st m (Rem χ st m C b) q → ∃ c g, IsNext χ st m (Rem χ st m C b) q (F q) c g := fun q hq => by
    obtain ⟨a1, a2, a3, c, g, g0, g1, g2, g3⟩ := h1 q hq
    rw [VIII11J.dd_dv] at g2
    rw [VIII11J.dd_dv, VIII11J.ll_lv] at g3
    exact ⟨c, g, hq, a1, a2, a3, g0, g1, g2, g3⟩
  refine ⟨⟨_, key b cb⟩, ?_⟩
  obtain ⟨q, hq, e⟩ := h2.surjOn cb
  obtain ⟨c, g, h⟩ := key q hq
  rw [e] at h
  exact ⟨q, c, g, h⟩

theorem flip1 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : FLIP1 cs χ st m := by
  have hm : 1 ≤ m := by omega
  intro C hC b hb
  refine ⟨(next_ex χ hM hm2 hst hC hb).1, (next_ex χ hM hm2 hst hC hb).2, fun b₁ c g hn => ⟨fun q hq h0 h1 => no_other hM χ hm hst hC hb hn hq h0 h1, ?_, g_nonneg χ hM hm2 hst hC hb hn⟩⟩
  obtain rfl := c_one hM χ hm hst hC hb hn
  refine ⟨rfl, ?_⟩
  have := hn.rel; rw [one_smul] at this; rw [this]; abel

end One

theorem unitProof_FIVEFLIPS1 : UNIT_FIVEFLIPS1 := by
  intro B W _ _ _ _ M cs hM χ m hm2
  exact ⟨VIII11M.st_ex hM χ, fun st hst => flip1 χ hM hm2 hst⟩

end FIVEFLIPS
