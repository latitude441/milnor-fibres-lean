/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DehnSommerville

@[expose] public section

/-!
# The cycle of the facets round a face with n - 1 vertices

HAND PROOF. Let the level be at least `2` and fix a face with `n - 1` vertices. A completion is a vertex that makes it a facet. (1) `nor1`, `nor_uniq`: the dual
vector of a completion is the normal of the span of the face; it is unique up to a factor, and `E(b, b') = 1` or `-1` for two completions (`pm1`). (2)
`cpn_time`: there is at most one completion at each time. (3) `mul3`: on completions `E` is multiplicative. (4) `nxt0`: each completion has a next one, at least
`2` and at most `h` time steps later, with `E = -1`; the map to the next one is a bijection. (5) `nxt_gap`: there is no completion between, because `E ≤ 0`
inside one period: a completion between would have `E = -1` with both ends, and by (3) the two ends would have `E = 1`. (6) `band`, `lst_ex`: so the signs of
`E` alternate in bands, and the completions form a list with period `m + 1`. (7) `fk_ex`, `fk_un`: a facet with given vectors on the face and a given sign on
the normal exists and is unique. (8) `cyc_ex`: hence the facets round the face form one cycle through any given facet.

FIDELITY. Support file. It states no printed result of the paper.
-/

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace FMSH

open F1 F16 FUSSPL VIII11M

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `N` is the set of all lifts of `n - 1` pairwise compatible labels. -/
structure IsRd (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) : Prop where
  pc : IsPC χ st m N
  card : (Wn χ m N 0).card + 1 = Fintype.card B

/-- `N` and the label of `b`. -/
def ad (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b : ℤ × B) : Set (ℤ × B) := N ∪ {x | SL χ st m b x}

/-- The place `b` is a COMPLETION of `N`: `N` and the label of `b` are an `m`-cluster. -/
def Cpn (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b : ℤ × B) : Prop := IsPl χ b ∧ IsCl χ st m (ad χ st m N b)

end Defs

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N : Set (ℤ × B)}

theorem ip_s (i : B) : ip M (simpleRoot i) (simpleRoot i) = 2 := by
  have h := F16.Glue.geometricForm_simpleRoot_self (M := M) i
  unfold ip; rw [LinearMap.smul_apply, LinearMap.smul_apply, h, smul_eq_mul, mul_one]

theorem ip_dd (u : W) (x : ℤ × B) : ip M (ρ cs u (dv χ x)) (ρ cs u (dv χ x)) = 2 := by
  rw [ip_rho]; unfold dv; rw [ip_rho, ip_s]

theorem ad_self (b : ℤ × B) : b ∈ ad χ st m N b := Or.inr (SL_refl χ b)

include hM hst hm in
theorem cpn_notin (hN : IsRd χ st m N) {b : ℤ × B} (hb : Cpn χ st m N b) : b ∉ N := fun h => by
  have e : ad χ st m N b = N := by
    ext x; refine ⟨fun hx => hx.elim id ?_, Or.inl⟩
    rintro ⟨k, rfl⟩; exact hN.pc.sh b h k
  have h1 := cl_card hM χ hm hst hb.2 0
  rw [e] at h1; have := hN.card; omega

include hM hst in
theorem ad_sh (k : ℤ) (b : ℤ × B) : ad χ st m N (shk χ st m k b) = ad χ st m N b := by
  ext x; unfold ad
  refine or_congr_right ⟨fun h => SL_trans hM χ hst ⟨k, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) h⟩

include hM hst in
theorem cpn_sh {b : ℤ × B} (hb : Cpn χ st m N b) (k : ℤ) : Cpn χ st m N (shk χ st m k b) :=
  ⟨sh_pl' hM χ hst hb.1 k, by rw [ad_sh hM χ hst]; exact hb.2⟩

include hM hst hm in
theorem not_SL (hN : IsRd χ st m N) {b e : ℤ × B} (hb : Cpn χ st m N b) (he : e ∈ N) : ¬ SL χ st m e b := by
  rintro ⟨k, rfl⟩; exact cpn_notin hM χ hm hst hN hb (hN.pc.sh e he k)

include hM hst hm in
theorem zr1 (hN : IsRd χ st m N) {b e : ℤ × B} (hb : Cpn χ st m N b) (he : e ∈ N) (h0 : b.1 ≤ e.1) (h1 : e.1 ≤ b.1 + LL - 1) : bk χ b e = 0 :=
  hb.2.1.cp e (Or.inl he) b (ad_self χ b) (not_SL hM χ hm hst hN hb he) e b (SL_refl χ e) (SL_refl χ b) (by omega) (by omega)

include hM hst hm in
theorem zr2 (hN : IsRd χ st m N) {b e : ℤ × B} (hb : Cpn χ st m N b) (he : e ∈ N) (h0 : e.1 ≤ b.1) (h1 : b.1 ≤ e.1 + LL - 1) : bk χ e b = 0 :=
  hb.2.1.cp b (ad_self χ b) e (Or.inl he) (fun h => not_SL hM χ hm hst hN hb he (SL_symm hM χ hst h)) b e (SL_refl χ b) (SL_refl χ e) (by omega) (by omega)

include hM hst in
/-- a place of the window of `N + b` is in `N` or it is the lift `b` of the window -/
theorem ad_win {b x : ℤ × B} {s : ℤ} (hx : x ∈ Wn χ m (ad χ st m N b) s) (hb : s ≤ b.1 ∧ b.1 ≤ s + LL - 1) : x ∈ N ∨ x = b := by
  have h := (mem_Wn χ).1 hx
  exact h.1.imp id fun h2 => (win_ne hM χ hb h.2 h2).symm

include hM hst hm in
/-- the vector `u d_b` is a normal of the span of the vectors of `N` -/
theorem nor1 (hN : IsRd χ st m N) {b : ℤ × B} (hb : Cpn χ st m N b) {y : ℤ × B → V} (ht : Tws χ st m N y) {u : W}
    (hu : ∀ e ∈ Wn χ m N b.1, y e = ρ cs u (lv χ e)) {e : ℤ × B} (he : e ∈ N) : ip M (ρ cs u (dv χ b)) (y e) = 0 := by
  obtain ⟨k, h1, h2⟩ := win_ex hM χ (m := m) (st := st) b.1 e
  have h3 := hN.pc.sh e he k
  have h4 := hu _ ((mem_Wn χ).2 ⟨h3, h1, h2⟩)
  have h5 : ip M (ρ cs u (dv χ b)) (y (shk χ st m k e)) = 0 := by
    rw [h4, ip_rho]; exact zr1 hM χ hm hst hN hb h3 h1 h2
  rw [tw_all hM χ hst hN.pc ht he, sgv_sg, map_smul, smul_eq_mul] at h5
  exact (mul_eq_zero.1 h5).resolve_left (sg_ne _)

include hM hst hm in
/-- the normal of the span of the vectors of `N` is unique up to a factor -/
theorem nor_uniq (hN : IsRd χ st m N) {b : ℤ × B} (hb : Cpn χ st m N b) {y : ℤ × B → V} (ht : Tws χ st m N y) {u : W}
    (hu : ∀ e ∈ Wn χ m N b.1, y e = ρ cs u (lv χ e)) {ν : V} (hν : ∀ e ∈ N, ip M ν (y e) = 0) :
    ν = ip M ν (ρ cs u (lv χ b)) • ρ cs u (dv χ b) := by
  have hL := L_pos hM χ (m := m)
  refine ip_ext (cs := cs) fun w => ?_
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hb.2 b.1 (ρ cs u⁻¹ w)
  have hw : w = ∑ a ∈ Wn χ m (ad χ st m N b) b.1, c a • ρ cs u (lv χ a) := by
    rw [← rho_inv' (cs := cs) u w, hc, map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, ip_rho]
  congr 1
  have ha' := (mem_Wn χ).1 ha
  rcases ad_win hM χ hst ha ⟨le_rfl, by omega⟩ with h | rfl
  · rw [← hu a ((mem_Wn χ).2 ⟨h, ha'.2⟩), hν a h, show ip M (dv χ b) (lv χ a) = 0 from zr1 hM χ hm hst hN hb h ha'.2.1 ha'.2.2, smul_zero]
  · rw [show ip M (dv χ a) (lv χ a) = 1 by have h := e1 hM χ (x := a) (y := a) rfl; rw [if_pos rfl] at h; exact h, smul_eq_mul, mul_one]

include hM hst hm in
theorem fct_N (hN : IsRd χ st m N) {b : ℤ × B} (hb : Cpn χ st m N b) {y f A} (h : Fct χ st m (ad χ st m N b) y f A) :
    Tws χ st m N y ∧ ∀ s, ∀ e ∈ Wn χ m N s, y e = ρ cs (f s) (lv χ e) :=
  ⟨fun a ha => h.tw a (Or.inl ha), fun s e he => h.el s e ((mem_Wn χ).2 ⟨Or.inl ((mem_Wn χ).1 he).1, ((mem_Wn χ).1 he).2⟩)⟩

include hM hst hm in
/-- the normals of two completions, taken in one facet of the first one -/
theorem nor_two (hN : IsRd χ st m N) {b b' : ℤ × B} (hb : Cpn χ st m N b) (hb' : Cpn χ st m N b') (h0 : b.1 < b'.1) (h1 : b'.1 ≤ b.1 + LL - 1) {y f A}
    (h : Fct χ st m (ad χ st m N b) y f A) : ρ cs (f b'.1) (dv χ b') = -bk χ b b' • ρ cs (f b.1) (dv χ b) := by
  have hL := L_pos hM χ (m := m)
  obtain ⟨ht, hu⟩ := fct_N hM χ hm hst hN hb h
  have h2 := nor_uniq hM χ hm hst hN hb ht (hu b.1) (fun e he => nor1 hM χ hm hst hN hb' ht (hu b'.1) he)
  rw [h2]
  congr 1
  have h3 : y b = ρ cs (f b.1) (lv χ b) := h.el b.1 b ((mem_Wn χ).2 ⟨ad_self χ b, le_rfl, by omega⟩)
  have h4 : y (shk χ st m 1 b) = ρ cs (f b'.1) (lv χ (shk χ st m 1 b)) := h.el b'.1 _ ((mem_Wn χ).2 ⟨h.clu.1.sh b (ad_self χ b) 1, by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩)
  have h5 : ip M (ρ cs (f b'.1) (dv χ b')) (y (shk χ st m 1 b)) = -(sg m * bk χ b b') := by
    rw [h4, ip_rho]; exact e4 hM χ hm hst hb'.1 hb.1
  rw [h.tw b (ad_self χ b), sgv_sg, map_smul, smul_eq_mul, h3] at h5
  exact mul_left_cancel₀ (sg_ne m) (by rw [h5]; ring)

include hM hst hm in
/-- `E(b, b') = 1` or `-1` for two completions in `L` successive times -/
theorem pm1 (hN : IsRd χ st m N) {b b' : ℤ × B} (hb : Cpn χ st m N b) (hb' : Cpn χ st m N b') (h0 : b.1 < b'.1) (h1 : b'.1 ≤ b.1 + LL - 1) :
    bk χ b b' = 1 ∨ bk χ b b' = -1 := by
  obtain ⟨y, f, h, -⟩ := fct_ex hM χ hm hst hb.2 1 0
  have h2 := nor_two hM χ hm hst hN hb hb' h0 h1 h
  have h3 := ip_dd (cs := cs) χ (f b'.1) b'
  rw [h2, map_smul, map_smul, LinearMap.smul_apply, ip_dd, smul_eq_mul, smul_eq_mul] at h3
  have h4 : (bk χ b b' - 1) * (bk χ b b' + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h
  · left; linarith
  · right; linarith

include hM hst hm in
/-- two completions of one time are equal -/
theorem cpn_time (hN : IsRd χ st m N) {b b' : ℤ × B} (hb : Cpn χ st m N b) (hb' : Cpn χ st m N b') (h0 : b.1 = b'.1) : b = b' := by
  by_contra hne
  obtain ⟨y, f, h, -⟩ := fct_ex hM χ hm hst hb.2 1 0
  obtain ⟨ht, hu⟩ := fct_N hM χ hm hst hN hb h
  have h2 := nor_uniq hM χ hm hst hN hb ht (hu b.1) (fun e he => nor1 hM χ hm hst hN hb' ht (hu b'.1) he)
  have h3 : ip M (ρ cs (f b'.1) (dv χ b')) (ρ cs (f b.1) (lv χ b)) = 0 := by
    rw [h0, ip_rho]
    have h4 := e1 hM χ (x := b) (y := b') h0
    rw [if_neg (Ne.symm hne)] at h4; exact h4
  rw [h3, zero_smul] at h2
  have h5 := ip_dd (cs := cs) χ (f b'.1) b'
  rw [h2, map_zero] at h5; norm_num at h5

include hM hst hm in
/-- `l_(b'')` in the basis of the cluster of `b'`, for `t(b') < t(b'')` -/
theorem exp2 (hN : IsRd χ st m N) {b' b'' : ℤ × B} (hb' : Cpn χ st m N b') (hb'' : Cpn χ st m N b'') (h0 : b'.1 < b''.1) (h1 : b''.1 ≤ b'.1 + LL - 1) :
    ∃ g : ℤ × B → ℝ, lv χ b'' = ∑ a ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), g a • lv χ a ∧ g b' = bk χ b' b'' ∧
      ∀ a ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), g a ≠ 0 → a = b' ∨ a ∈ N ∧ b'.1 ≤ a.1 := by
  have hL := L_pos hM χ (m := m)
  obtain ⟨g, hg⟩ := l_span hM χ hm hst hb'.2 (b''.1 - LL + 1) (lv χ b'')
  have hZ := (Cmp_def χ).1 (Wn_Cmp hM χ hb'.2.1 (b''.1 - LL + 1))
  have key : ∀ a ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), (∀ z ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), z.1 < a.1 → g z = 0) → bk χ a b'' = g a := by
    intro a ha h
    have e : bk χ a b'' = ∑ z ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), g z * bk χ a z := by
      unfold bk; conv_lhs => rw [hg]
      rw [map_sum]; exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
    rw [e, Finset.sum_eq_single a]
    · rw [e1 hM χ rfl, if_pos rfl, mul_one]
    · intro z hz hne
      rcases lt_or_ge z.1 a.1 with h1 | h1
      · rw [h z hz h1, zero_mul]
      · rw [hZ.2 a ha z hz hne.symm h1, mul_zero]
    · exact fun h => absurd ha h
  have cl2 : ∀ a ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), a.1 < b'.1 → g a = 0 := by
    intro a
    induction hn : (a.1 - (b''.1 - LL + 1)).toNat using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      intro ha hlt
      have ha' := (mem_Wn χ).1 ha
      rw [← key a ha fun z hz hz1 => ih _ (by have := ((mem_Wn χ).1 hz).2.1; omega) z rfl hz (by omega)]
      rcases ad_win hM χ hst ha ⟨by omega, by omega⟩ with h | rfl
      · exact zr2 hM χ hm hst hN hb'' h (by omega) (by omega)
      · exact absurd hlt (lt_irrefl _)
  have hbm : b' ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1) := (mem_Wn χ).2 ⟨ad_self χ b', by omega, by omega⟩
  refine ⟨g, hg, (key b' hbm cl2).symm, fun a ha hne => ?_⟩
  rcases ad_win hM χ hst ha ⟨by omega, by omega⟩ with h | rfl
  · exact Or.inr ⟨h, by by_contra h2; exact hne (cl2 a ha (by omega))⟩
  · exact Or.inl rfl

include hM hst hm in
/-- `E(b, b'') = E(b, b') E(b', b'')` for three completions in this order of time, `t(b'') ≤ t(b) + L` -/
theorem mul3 (hN : IsRd χ st m N) {b b' b'' : ℤ × B} (hb : Cpn χ st m N b) (hb' : Cpn χ st m N b') (hb'' : Cpn χ st m N b'') (h0 : b.1 < b'.1) (h1 : b'.1 < b''.1)
    (h2 : b''.1 ≤ b.1 + LL) : bk χ b b'' = bk χ b b' * bk χ b' b'' := by
  obtain ⟨g, g1, g2, g3⟩ := exp2 hM χ hm hst hN hb' hb'' h1 (by omega)
  have hbm : b' ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1) := (mem_Wn χ).2 ⟨ad_self χ b', by omega, by omega⟩
  have e : bk χ b b'' = ∑ z ∈ Wn χ m (ad χ st m N b') (b''.1 - LL + 1), g z * bk χ b z := by
    unfold bk; conv_lhs => rw [g1]
    rw [map_sum]; exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
  rw [e, Finset.sum_eq_single b', g2, mul_comm]
  · intro z hz hne
    by_cases h : g z = 0
    · rw [h, zero_mul]
    · obtain ⟨h3, h4⟩ := (g3 z hz h).resolve_left hne
      have h5 := ((mem_Wn χ).1 hz).2.2
      rcases (show z.1 ≤ b.1 + LL - 1 ∨ z.1 = b.1 + LL by omega) with h6 | h6
      · rw [zr1 hM χ hm hst hN hb h3 (by omega) h6, mul_zero]
      · have h7 := e4 hM χ hm hst hb.1 (hN.pc.pl _ (hN.pc.sh z h3 (-1)))
        rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero'] at h7
        rw [h7, zr2 hM χ hm hst hN hb (hN.pc.sh z h3 (-1)) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)]; ring
  · exact fun h => absurd hbm h

end A

end FMSH

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace FMSH

open F1 F16 FUSSPL VIII11M

section B

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N : Set (ℤ × B)}

/-- the relation (3.1) for the vectors `l`, with coefficients at places of `N` strictly between -/
def Rel (χ : Bicolouring cs) (N : Set (ℤ × B)) (b b' : ℤ × B) (κ : (ℤ × B) →₀ ℝ) : Prop :=
  (∀ e ∈ κ.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b'.1) ∧ lv χ b + lv χ b' = κ.sum fun e r => r • lv χ e

theorem ho2 (hM : IsIrreducible M) (χ : Bicolouring cs) : (2 : ℤ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM

include hM hst in
/-- the map to the next completion -/
theorem nxt0 (hm2 : 2 ≤ m) (hN : IsRd χ st m N) : ∃ F : ℤ × B → ℤ × B, (∀ b, Cpn χ st m N b → Cpn χ st m N (F b) ∧ b.1 + 2 ≤ (F b).1 ∧ (F b).1 ≤ b.1 + χ.order ∧
    bk χ b (F b) = -1 ∧ ∃ κ, Rel χ N b (F b) κ) ∧ Set.BijOn F {b | Cpn χ st m N b} {b | Cpn χ st m N b} := by
  have hm : 1 ≤ m := by omega
  have h2h := two_h hM χ hm2
  have hh := ho2 hM χ
  have hω := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨-, -, -, -, hx, -⟩ := VIII11C.unitProof_VIII11C B W M cs hM χ (VIII11J.om M) hω st hst' m hm2
  have eC : ∀ b, VIII11C.Cpl χ (VIII11J.om M) st m N b ↔ Cpn χ st m N b := by
    intro b
    have e : (N ∪ Set.range fun k : ℤ => FUSSPL.shk χ st m k b) = ad χ st m N b := by
      ext x; unfold ad SL; simp only [Set.mem_union, Set.mem_range, Set.mem_setOf_eq, eq_comm]
    unfold VIII11C.Cpl Cpn
    rw [VIII11J.mcl_cl hM χ hst hm, e]; rfl
  have eN : {x ∈ N | 0 ≤ x.1 ∧ x.1 < VIII11C.per χ m} = (Wn χ m N 0 : Set (ℤ × B)) := by
    ext x; rw [Finset.mem_coe, mem_Wn, VIII11J.per_Lp]; simp only [Set.mem_setOf_eq]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega
  obtain ⟨F, h1, h2⟩ := hx N ((VIII11J.comp_pc hM χ hst hm N).2 hN.pc) (by rw [eN, Set.ncard_coe_finset]; exact hN.card)
  have eS : {b | VIII11C.Cpl χ (VIII11J.om M) st m N b} = {b | Cpn χ st m N b} := Set.ext eC
  rw [eS] at h2
  refine ⟨F, fun b hb => ?_, h2⟩
  obtain ⟨a1, a2, a3, c, g, hc, a4, a5, a6⟩ := h1 b ((eC b).2 hb)
  have a1 := (eC _).1 a1
  have a6' : bk χ b (F b) = -1 / c := by rw [← a6, VIII11J.ll_lv, VIII11J.dd_dv]; rfl
  have hE : bk χ b (F b) = -1 := by
    rcases pm1 hM χ hm hst hN hb a1 (by omega) (by omega) with h | h
    · rw [h] at a6'
      have : (-1 : ℝ) / c < 0 := div_neg_of_neg_of_pos (by norm_num) hc
      linarith
    · exact h
  have hc1 : c = 1 := by
    rw [hE] at a6'; field_simp at a6'; linarith
  refine ⟨a1, a2, a3, hE, g, a4, ?_⟩
  have a5 : dv χ (F b) = -dv χ b + g.sum fun e r => r • dv χ e := by rw [hc1, one_smul, VIII11J.dd_dv] at a5; exact a5
  refine gam_inj hM χ hm hst (cs := cs) (m := m) (st := st) ?_
  have hpl : ∀ e ∈ g.support, IsPl χ e := fun e he => hN.pc.pl e (a4 e he).1
  have e1 : (g.sum fun e r => r • lv χ e) - ρ cs gg (g.sum fun e r => r • lv χ e) = g.sum fun e r => r • dv χ e := by
    unfold Finsupp.sum
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e he => by rw [map_smul, ← smul_sub, ← dl hM χ (hpl e he)]
  rw [e1, map_add, add_sub_add_comm, ← dl hM χ hb.1, ← dl hM χ a1.1, a5]; abel

include hM hst in
/-- no completion is strictly between `b` and the next one -/
theorem nxt_gap (hm : 1 ≤ m) (hN : IsRd χ st m N) {b b' b'' : ℤ × B} (hb : Cpn χ st m N b) (hb' : Cpn χ st m N b') (hb'' : Cpn χ st m N b'') (h0 : b''.1 ≤ b.1 + χ.order)
    (hE : bk χ b b'' = -1) (h1 : b.1 < b'.1) : b''.1 ≤ b'.1 := by
  by_contra h2
  push Not at h2
  have hh := ho2 hM χ
  have hL : (χ.order : ℤ) + 2 ≤ LL := by unfold Lp; nlinarith [show (1 : ℤ) ≤ m by exact_mod_cast hm]
  have h3 := mul3 hM χ hm hst hN hb hb' hb'' h1 h2 (by omega)
  have h4 : bk χ b b' ≤ 0 := SMALLROWS.bk_nonpos hM χ hb.1 hb'.1 (by omega) (by omega)
  have h5 : bk χ b' b'' ≤ 0 := SMALLROWS.bk_nonpos hM χ hb'.1 hb''.1 (by omega) (by omega)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h4 h5]

include hM hst in
/-- the sign of `E(x, y)` in the band `(j - 1) h < t_y - t_x ≤ j h` -/
theorem band (j : ℕ) (x y : ℤ × B) (hx : IsPl χ x) (hy : IsPl χ y) (h0 : ((j : ℤ) - 1) * χ.order < y.1 - x.1) (h1 : y.1 - x.1 ≤ j * χ.order) (hj : 1 ≤ j) :
    0 ≤ (-1 : ℝ) ^ j * bk χ x y := by
  have hh := ho2 hM χ
  induction j, hj using Nat.le_induction generalizing y with
  | base =>
    have := SMALLROWS.bk_nonpos hM χ hx hy (by push_cast at h0; linarith) (by push_cast at h1; linarith)
    rw [pow_one]; linarith
  | succ j hj ih =>
    have h2 := ih (dn χ st y) (dn_pl hM χ hst hy) (by change _ < y.1 - χ.order - x.1; push_cast at h0; linarith) (by change y.1 - χ.order - x.1 ≤ _; push_cast at h1; linarith)
    have h3 : bk χ x (dn χ st y) = -bk χ x y := by unfold bk; rw [lv_dn hM χ hst, map_neg]
    rw [h3] at h2; rw [pow_succ]; linarith

/-- the number `e_k` of a strictly increasing list of places: differences -/
theorem time_ge {t : ℤ → ℤ} (h : ∀ k, t k + 1 ≤ t (k + 1)) {j k : ℤ} (hjk : j ≤ k) : t j + (k - j) ≤ t k := by
  have h1 : Monotone fun k => t k - k := monotone_int_of_le_succ fun k => by have := h k; omega
  have h2 := h1 hjk; dsimp only at h2; omega

/-- THE LIST OF THE COMPLETIONS (Lemma 3 without the facets). -/
structure Lst (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (e : ℤ → ℤ × B) : Prop where
  cp : ∀ k, Cpn χ st m N (e k)
  all : ∀ b, Cpn χ st m N b → ∃ k, b = e k
  lo : ∀ k, (e k).1 + 2 ≤ (e (k + 1)).1
  hi : ∀ k, (e (k + 1)).1 ≤ (e k).1 + χ.order
  two : ∀ k, (e k).1 + χ.order + 2 ≤ (e (k + 2)).1
  sh : ∀ k, e (k + (m + 1)) = shk χ st m 1 (e k)
  val : ∀ k, ∀ j : ℕ, j ≤ m → bk χ (e k) (e (k + j)) = (-1) ^ j
  rel : ∀ k, ∃ κ, Rel χ N (e k) (e (k + 1)) κ

include hM hst in
theorem lst_ex (hm2 : 2 ≤ m) (hN : IsRd χ st m N) {b0 : ℤ × B} (hb0 : Cpn χ st m N b0) : ∃ e, Lst χ st m N e ∧ e 0 = b0 := by
  have hm : 1 ≤ m := by omega
  have h2h := two_h hM χ hm2
  have hh := ho2 hM χ
  have hLL : LL = m * χ.order + 2 := rfl
  obtain ⟨F, h1, h2⟩ := nxt0 hM χ hst hm2 hN
  let P := {b | Cpn χ st m N b}
  let σ : Equiv.Perm P := Set.BijOn.equiv F h2
  have hσ : ∀ p : P, (σ p).1 = F p.1 := fun p => rfl
  let e : ℤ → ℤ × B := fun k => ((σ ^ k) ⟨b0, hb0⟩ : P).1
  have hcp : ∀ k, Cpn χ st m N (e k) := fun k => ((σ ^ k) ⟨b0, hb0⟩ : P).2
  have hsu : ∀ k, e (k + 1) = F (e k) := fun k => by
    change ((σ ^ (k + 1)) ⟨b0, hb0⟩ : P).1 = _
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hσ]
  have lo : ∀ k, (e k).1 + 2 ≤ (e (k + 1)).1 := fun k => by rw [hsu]; exact (h1 _ (hcp k)).2.1
  have hi : ∀ k, (e (k + 1)).1 ≤ (e k).1 + χ.order := fun k => by rw [hsu]; exact (h1 _ (hcp k)).2.2.1
  have hE : ∀ k, bk χ (e k) (e (k + 1)) = -1 := fun k => by rw [hsu]; exact (h1 _ (hcp k)).2.2.2.1
  have rel : ∀ k, ∃ κ, Rel χ N (e k) (e (k + 1)) κ := fun k => by rw [hsu]; exact (h1 _ (hcp k)).2.2.2.2
  have mono : ∀ {j k : ℤ}, j ≤ k → (e j).1 + (k - j) ≤ (e k).1 := fun hjk => time_ge (t := fun k => (e k).1) (fun k => by have := lo k; omega) hjk
  have all : ∀ b, Cpn χ st m N b → ∃ k, b = e k := by
    intro b hb
    obtain ⟨k, hk, hk2⟩ := Int.exists_greatest_of_bdd (P := fun k => (e k).1 ≤ b.1)
      ⟨|b.1 - (e 0).1|, fun z hz => by
        by_contra h; push Not at h
        have := mono (j := 0) (k := z) (le_trans (abs_nonneg _) h.le); have h3 := le_abs_self (b.1 - (e 0).1); omega⟩
      ⟨-|b.1 - (e 0).1|, by
        have h3 := neg_abs_le (b.1 - (e 0).1)
        have := mono (j := -|b.1 - (e 0).1|) (k := 0) (by have := abs_nonneg (b.1 - (e 0).1); omega); omega⟩
    rcases hk.lt_or_eq with h | h
    · have h3 := nxt_gap hM χ hst hm hN (hcp k) hb (hcp (k + 1)) (hi k) (hE k) h
      have := hk2 (k + 1) h3; omega
    · exact ⟨k, (cpn_time hM χ hm hst hN (hcp k) hb h).symm⟩
  have inj : ∀ {j k : ℤ}, (e j).1 < (e k).1 → j < k := fun {j k} h => by
    by_contra h3; push Not at h3; have := mono h3; omega
  choose S hS using fun k => all _ (cpn_sh hM χ hst (hcp k) 1)
  have tS : ∀ k, (e (S k)).1 = (e k).1 + LL := fun k => by rw [← hS k, sh_fst', one_mul]
  have Ssu : ∀ k, S (k + 1) = S k + 1 := by
    intro k
    have a1 : S k < S (k + 1) := inj (by rw [tS, tS]; have := lo k; omega)
    by_contra hne
    obtain ⟨j, hj⟩ := all _ (cpn_sh hM χ hst (hcp (S k + 1)) (-1))
    have tj : (e j).1 = (e (S k + 1)).1 - LL := by rw [← hj, sh_fst']; ring
    have b1 : k < j := inj (by rw [tj]; have := lo (S k); rw [tS] at this; omega)
    have b2 : j < k + 1 := inj (by
      rw [tj]
      have := mono (j := S k + 1 + 1) (k := S (k + 1)) (by omega)
      have c := lo (S k + 1); rw [tS] at this; omega)
    omega
  have Sad : ∀ k, S k = k + S 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => ring
    | succ k ih => rw [Ssu, ih]; ring
    | pred k ih => have := Ssu (-k - 1); rw [sub_add_cancel, ih] at this; omega
  have val : ∀ k, ∀ j : ℕ, (e (k + j)).1 ≤ (e k).1 + LL → bk χ (e k) (e (k + j)) = (-1) ^ j := by
    intro k j
    induction j with
    | zero => intro _; have h := e1 hM χ (x := e k) (y := e k) rfl; rw [if_pos rfl] at h; simpa using h
    | succ j ih =>
      intro hle
      have h4 := lo (k + j)
      push_cast at hle ⊢
      rw [← add_assoc] at hle ⊢
      have h5 := ih (by omega)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Nat.cast_zero, add_zero, zero_add, pow_one]; exact hE k
      · have h6 := mono (j := k) (k := k + j) (by omega)
        rw [mul3 hM χ hm hst hN (hcp k) (hcp (k + j)) (hcp (k + j + 1)) (by omega) (by omega) hle, h5, hE, pow_succ]
  have bnd : ∀ k, ∀ j : ℕ, (e (k + j)).1 ≤ (e k).1 + LL - 1 → ((j : ℤ) - 1) * χ.order < (e (k + j)).1 - (e k).1 ∧ (e (k + j)).1 - (e k).1 ≤ j * χ.order := by
    intro k j
    induction j with
    | zero => intro _; push_cast; rw [add_zero]; constructor <;> linarith
    | succ j ih =>
      intro hle
      have h4 := lo (k + j)
      have h4' := hi (k + j)
      have hv := val k (j + 1) (by omega)
      push_cast at hle hv ⊢
      rw [← add_assoc] at hle hv ⊢
      have h5 := ih (by omega)
      refine ⟨?_, by linarith [h5.2]⟩
      by_contra h6; push Not at h6
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · push_cast at h4 h6; rw [add_zero] at h4 h6; linarith
      · have h7 := band hM χ hst j (e k) (e (k + j + 1)) (hcp _).1 (hcp _).1 (by linarith [h5.1]) (by linarith) hj
        rw [hv, pow_succ, ← mul_assoc, ← mul_pow] at h7; norm_num at h7
  obtain ⟨r, hr⟩ : ∃ r : ℕ, S 0 = r + 1 := by
    have h3 : 0 < S 0 := inj (by rw [tS]; omega)
    exact ⟨(S 0 - 1).toNat, by omega⟩
  have hrm : r = m := by
    have t1 : (e (0 + (r + 1 : ℕ))).1 = (e 0).1 + LL := by rw [← tS 0, hr]; push_cast; rw [zero_add]
    have t2 : (e (0 + r + 1)).1 = (e 0).1 + LL := by rw [← t1]; push_cast; rw [add_assoc]
    have h4 := lo (0 + r)
    have h4' := hi (0 + r)
    have h5 := bnd 0 r (by omega)
    have h6 := val 0 (r + 1) (by omega)
    have h7 : e (0 + (r + 1 : ℕ)) = shk χ st m 1 (e 0) := by rw [hS 0, hr]; push_cast; rw [zero_add]
    rw [h7, e4 hM χ hm hst (hcp 0).1 (hcp 0).1, e1 hM χ rfl, if_pos rfl, mul_one] at h6
    have u1 : (m : ℤ) * χ.order < (r + 1) * χ.order := by nlinarith [h5.2]
    have u2 : ((r : ℤ) - 1) * χ.order < (m + 1) * χ.order := by nlinarith [h5.1]
    have u1' : (m : ℤ) < r + 1 := lt_of_mul_lt_mul_right u1 (by omega)
    have u2' : (r : ℤ) - 1 < m + 1 := lt_of_mul_lt_mul_right u2 (by omega)
    rcases (show r = m ∨ r = m + 1 by omega) with h | h
    · exact h
    · exfalso
      rw [h] at h6; unfold sg at h6
      rcases Nat.even_or_odd m with hm' | hm'
      · rw [if_pos (by exact_mod_cast hm'), pow_succ, pow_succ, hm'.neg_one_pow] at h6; norm_num at h6
      · rw [if_neg (by rw [Int.not_even_iff_odd]; exact_mod_cast hm'), pow_succ, pow_succ, hm'.neg_one_pow] at h6; norm_num at h6
  have hsh : ∀ k, e (k + (m + 1)) = shk χ st m 1 (e k) := fun k => by rw [hS k, Sad k, hr, hrm]
  have hm1 : ∀ k, ∀ j : ℕ, j ≤ m → (e (k + j)).1 ≤ (e k).1 + LL - 2 := by
    intro k j hj
    have t := hsh k
    have t' : (e (k + (m + 1))).1 = (e k).1 + LL := by rw [t, sh_fst', one_mul]
    have h3 := mono (j := k + j) (k := k + m) (by omega)
    have h4 := lo (k + m); rw [add_assoc, t'] at h4; omega
  have two : ∀ k, (e k).1 + χ.order + 2 ≤ (e (k + 2)).1 := by
    intro k
    have h3 := val k 2 (by have := hm1 k 2 hm2; omega)
    by_contra h4; push Not at h4
    have h5 := mono (j := k) (k := k + 2) (by omega)
    have h6 := SMALLROWS.bk_nonpos hM χ (hcp k).1 (hcp (k + 2)).1 (by omega) (by omega)
    push_cast at h3; rw [h3] at h6; norm_num at h6
  exact ⟨e, ⟨hcp, all, lo, hi, two, hsh, fun k j hj => val k j (by have := hm1 k j hj; omega), rel⟩, by change ((σ ^ (0 : ℤ)) ⟨b0, hb0⟩ : P).1 = b0; rw [zpow_zero]; rfl⟩

end B

end FMSH

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace FMSH

open F1 F16 FUSSPL VIII11M

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- THE CYCLE OF THE FACETS OVER A FACE WITH `n - 1` VERTICES. `N`: the lifts of the labels of the face, `Y x`, `x ∈ N`: its vectors. -/
structure Cyc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (Y : ℤ × B → B →₀ ℝ) (ν : B →₀ ℝ) (e : ℤ → ℤ × B) (y : ℤ → ℤ × B → B →₀ ℝ) (f : ℤ → ℤ → W)
    (F : ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop where
  lst : Lst χ st m N e
  fct : ∀ k, Fct χ st m (ad χ st m N (e k)) (y k) (f k) (F k)
  same : ∀ k, ∀ x ∈ N, y k x = Y x
  grp : ∀ k, f (k + 1) (e k).1 = f k (e k).1
  nor : ∀ x ∈ N, ip M ν (Y x) = 0
  val : ∀ k, ip M ν (y k (e k)) = sg k
  relv : ∀ k, ∃ κ, Rel χ N (e k) (e (k + 1)) κ ∧ y k (e k) + y (k + 1) (e (k + 1)) = κ.sum fun x r => r • Y x
  inj : ∀ j k, F j = F k ↔ (2 * (m + 1) : ℤ) ∣ j - k
  all : ∀ A ∈ Fcs χ st m, (∀ x ∈ N, cl χ st m x (Y x) ∈ A) → ∃ k, A = F k

end Defs

section C

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N : Set (ℤ × B)}

theorem sg_pm (n : ℤ) : sg n = 1 ∨ sg n = -1 := by unfold sg; split_ifs <;> simp

theorem sg_su (n : ℤ) : sg (n + 1) = -sg n := by
  rw [sg_add, show sg 1 = -1 by unfold sg; rw [if_neg (by decide)]]; ring

include hM in
theorem bk_self (b : ℤ × B) : bk χ b b = 1 := by have h := e1 hM χ (x := b) (y := b) rfl; rwa [if_pos rfl] at h

include hM hm in
theorem LL_big : (χ.order : ℤ) + 2 ≤ LL := by
  have hh := ho2 hM χ
  unfold Lp; nlinarith [show (1 : ℤ) ≤ m by exact_mod_cast hm]

/-- a normal of length `√2` is `± u d_b` -/
theorem nor_pm {ν : V} (h2 : ip M ν ν = 2) {u : W} {b : ℤ × B} {r : ℝ} (h : ν = r • ρ cs u (dv χ b)) : r = 1 ∨ r = -1 := by
  rw [h, map_smul, map_smul, LinearMap.smul_apply, ip_dd, smul_eq_mul, smul_eq_mul] at h2
  have h4 : (r - 1) * (r + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h
  · left; linarith
  · right; linarith

include hM hst hm in
/-- the vectors of `N` on one window determine them -/
theorem win_all (hN : IsPC χ st m N) {y y' : ℤ × B → V} (h : Tws χ st m N y) (h' : Tws χ st m N y') {s : ℤ} (e : ∀ x ∈ Wn χ m N s, y x = y' x) : ∀ x ∈ N, y x = y' x := by
  intro x hx
  obtain ⟨k, h1, h2⟩ := win_ex hM χ (m := m) (st := st) s x
  have h3 := e _ ((mem_Wn χ).2 ⟨hN.sh x hx k, h1, h2⟩)
  rw [tw_all hM χ hst hN h hx, tw_all hM χ hst hN h' hx, sgv_sg, sgv_sg] at h3
  exact smul_right_injective _ (sg_ne _) h3

include hM hst hm in
/-- EXISTENCE: the facet with the vectors of `N`, the label of `b` and a given sign on the normal -/
theorem fk_ex (hN : IsRd χ st m N) {b : ℤ × B} (hb : Cpn χ st m N b) {Y : ℤ × B → V} (hY : Tws χ st m N Y) {ν : V} (h2 : ip M ν ν = 2) (hν : ∀ x ∈ N, ip M ν (Y x) = 0)
    {u0 : W} (hu : ∀ x ∈ Wn χ m N b.1, Y x = ρ cs u0 (lv χ x)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ y f A, Fct χ st m (ad χ st m N b) y f A ∧ (∀ x ∈ N, y x = Y x) ∧ ip M ν (y b) = σ := by
  have hL := LL_big hM χ hm
  have hh := ho2 hM χ
  have h3 := nor_uniq hM χ hm hst hN hb hY hu hν
  set r := ip M ν (ρ cs u0 (lv χ b)) with hr
  have h4 := nor_pm χ h2 h3
  have key : ∀ u : W, (∀ x ∈ Wn χ m N b.1, Y x = ρ cs u (lv χ x)) → ip M ν (ρ cs u (lv χ b)) = σ → ∃ y f A, Fct χ st m (ad χ st m N b) y f A ∧ (∀ x ∈ N, y x = Y x) ∧ ip M ν (y b) = σ := by
    intro u h5 h6
    obtain ⟨y, f, h7, h8⟩ := fct_ex hM χ hm hst hb.2 u b.1
    obtain ⟨a1, a2⟩ := fct_N hM χ hm hst hN hb h7
    refine ⟨y, f, _, h7, win_all hM χ hm hst hN.pc a1 hY (s := b.1) fun x hx => by rw [a2 _ x hx, h8, h5 x hx], ?_⟩
    rw [h7.el b.1 b ((mem_Wn χ).2 ⟨ad_self χ b, le_rfl, by omega⟩), h8, h6]
  by_cases h5 : r = σ
  · exact key u0 hu (by rw [← h5])
  · have h6 : σ = -r := by
      rcases h4 with h | h <;> rcases hσ with h' | h'
      · exact absurd (h.trans h'.symm) h5
      · rw [h, h']
      · rw [h, h']; norm_num
      · exact absurd (h.trans h'.symm) h5
    refine key (u0 * (Fw χ b.1 * cs.simple b.2 * (Fw χ b.1)⁻¹)) (fun x hx => ?_) ?_
    · have hx' := (mem_Wn χ).1 hx
      rw [rho_mul, refl_d, show ip M (dv χ b) (lv χ x) = 0 from zr1 hM χ hm hst hN hb hx'.1 hx'.2.1 hx'.2.2, zero_smul, sub_zero, hu x hx]
    · rw [rho_mul, refl_d, show ip M (dv χ b) (lv χ b) = 1 from bk_self hM χ b, one_smul, map_sub, map_sub, ← hr, h6]
      have h7 : ip M ν (ρ cs u0 (dv χ b)) = 2 * r := by
        conv_lhs => rw [h3]
        rw [map_smul, LinearMap.smul_apply, ip_dd, smul_eq_mul]; ring
      rw [h7]; ring

include hM hst hm in
/-- UNIQUENESS of this facet -/
theorem fk_un (hN : IsRd χ st m N) {b : ℤ × B} (hb : Cpn χ st m N b) {Y : ℤ × B → V} {ν : V} (hν : ∀ x ∈ N, ip M ν (Y x) = 0) {y f A y' f' A'}
    (h : Fct χ st m (ad χ st m N b) y f A) (h' : Fct χ st m (ad χ st m N b) y' f' A') (e : ∀ x ∈ N, y x = Y x) (e' : ∀ x ∈ N, y' x = Y x) (hv : ip M ν (y b) = ip M ν (y' b)) (h0 : ip M ν (y b) ≠ 0) :
    A = A' ∧ f = f' := by
  have hL := LL_big hM χ hm
  have hh := ho2 hM χ
  have hbm : b ∈ Wn χ m (ad χ st m N b) b.1 := (mem_Wn χ).2 ⟨ad_self χ b, le_rfl, by omega⟩
  obtain ⟨a1, a2⟩ := fct_N hM χ hm hst hN hb h
  obtain ⟨a1', a2'⟩ := fct_N hM χ hm hst hN hb h'
  have h1 := nor_uniq hM χ hm hst hN hb a1 (a2 b.1) (ν := ν) (fun x hx => by rw [e x hx]; exact hν x hx)
  have h2 := nor_uniq hM χ hm hst hN hb a1' (a2' b.1) (ν := ν) (fun x hx => by rw [e' x hx]; exact hν x hx)
  rw [← h.el b.1 b hbm] at h1
  rw [← h'.el b.1 b hbm, ← hv] at h2
  have h3 : ρ cs (f b.1) (dv χ b) = ρ cs (f' b.1) (dv χ b) := smul_right_injective _ h0 (h1.symm.trans h2)
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hb.2 b.1 (dv χ b)
  have hZ := (Cmp_def χ).1 (Wn_Cmp hM χ hb.2.1 b.1)
  rw [← Finset.add_sum_erase _ _ hbm] at hc
  have h4 : c b = 2 := by
    have h5 := ip_dd (cs := cs) χ 1 b
    rw [rho_one] at h5
    have h5b := congrArg (ip M (dv χ b)) hc
    rw [h5] at h5b
    replace h5 := h5b.symm
    rw [map_add, map_smul, map_sum, Finset.sum_eq_zero, add_zero, show ip M (dv χ b) (lv χ b) = 1 from bk_self hM χ b, smul_eq_mul, mul_one] at h5
    · exact h5
    · intro x hx
      have hx1 := Finset.mem_of_mem_erase hx
      rw [map_smul, show ip M (dv χ b) (lv χ x) = 0 from hZ.2 b hbm x hx1 (Finset.ne_of_mem_erase hx).symm ((mem_Wn χ).1 hx1).2.1, smul_zero]
  have h6 : ∀ x ∈ (Wn χ m (ad χ st m N b) b.1).erase b, ρ cs (f b.1) (lv χ x) = ρ cs (f' b.1) (lv χ x) := by
    intro x hx
    have hx1 := Finset.mem_of_mem_erase hx
    have hx2 := (ad_win hM χ hst hx1 ⟨le_rfl, by omega⟩).resolve_right (Finset.ne_of_mem_erase hx)
    rw [← h.el b.1 x hx1, ← h'.el b.1 x hx1, e x hx2, e' x hx2]
  have h7 : f b.1 = f' b.1 := by
    refine el_uniq χ hM hm hst hb.2 b.1 fun x hx => ?_
    by_cases hxb : x = b
    · subst hxb
      rw [hc, map_add, map_add, map_sum, map_sum] at h3
      rw [Finset.sum_congr rfl fun z hz => by rw [map_smul, h6 z hz, ← map_smul]] at h3
      have h8 := add_right_cancel h3
      rw [map_smul, map_smul] at h8
      exact smul_right_injective _ (by rw [h4]; norm_num) h8
    · exact h6 x (Finset.mem_erase.2 ⟨hxb, hx⟩)
  have h8 : A = A' := by rw [fct_fac hM χ hm hst h b.1, fct_fac hM χ hm hst h' b.1, h7]
  subst h8
  exact ⟨rfl, (fct_uniq hM χ hm hst h h').2.2⟩

include hM hst in
theorem sub_pc {C : Set (ℤ × B)} (hC : IsPC χ st m C) (h : N ⊆ C) (hs : ∀ x ∈ N, ∀ k : ℤ, shk χ st m k x ∈ N) : IsPC χ st m N :=
  ⟨fun x hx => hC.pl x (h hx), hs, fun x hx y hy hne => hC.cp x (h hx) y (h hy) hne⟩

include hM hst hm in
theorem card_ad (hN : IsRd χ st m N) {b : ℤ × B} (hb : b ∉ N) (hw : 0 ≤ b.1 ∧ b.1 ≤ 0 + LL - 1) : (Wn χ m (ad χ st m N b) 0).card = Fintype.card B := by
  have e : Wn χ m (ad χ st m N b) 0 = insert b (Wn χ m N 0) := by
    ext x; rw [Finset.mem_insert]
    refine ⟨fun hx => (ad_win hM χ hst hx hw).symm.imp id fun h => (mem_Wn χ).2 ⟨h, ((mem_Wn χ).1 hx).2⟩, ?_⟩
    rintro (rfl | hx)
    · exact (mem_Wn χ).2 ⟨ad_self χ x, hw⟩
    · exact (mem_Wn χ).2 ⟨Or.inl ((mem_Wn χ).1 hx).1, ((mem_Wn χ).1 hx).2⟩
  rw [e, Finset.card_insert_of_notMem fun h => hb ((mem_Wn χ).1 h).1, hN.card]

include hM hst hm in
/-- a cluster that contains `N` is `N` with one completion -/
theorem cl_ad (hN : IsRd χ st m N) {C : Set (ℤ × B)} (hC : IsCl χ st m C) (h : N ⊆ C) : ∃ b, Cpn χ st m N b ∧ C = ad χ st m N b := by
  have h1 := cl_card hM χ hm hst hC 0
  have h2 : ∃ b ∈ Wn χ m C 0, b ∉ Wn χ m N 0 := by
    by_contra h3; push Not at h3
    have := Finset.card_le_card (show Wn χ m C 0 ⊆ Wn χ m N 0 from h3); have := hN.card; omega
  obtain ⟨b, hb, hb2⟩ := h2
  have hb' := (mem_Wn χ).1 hb
  have hbN : b ∉ N := fun h3 => hb2 ((mem_Wn χ).2 ⟨h3, hb'.2⟩)
  have h3 : ad χ st m N b ⊆ C := by
    rintro x (hx | ⟨k, rfl⟩)
    · exact h hx
    · exact hC.1.sh b hb'.1 k
  have h4 : IsPC χ st m (ad χ st m N b) := sub_pc hM χ hst hC.1 h3 fun x hx k => hx.imp (fun h => hN.pc.sh x h k) fun h => SL_trans hM χ hst h ⟨k, rfl⟩
  have h5 := cl_of_card hM χ hm hst h4 0 (card_ad hM χ hm hst hN hbN hb'.2)
  exact ⟨b, ⟨hC.1.pl b hb'.1, h5⟩, (h5.eq_of_ge hC.1 h3).symm ▸ rfl⟩

include hM hst hm in
/-- a cluster without one label -/
theorem rd_of {C : Set (ℤ × B)} (hC : IsCl χ st m C) {a : ℤ × B} (ha : a ∈ C) :
    IsRd χ st m (C \ {x | SL χ st m a x}) ∧ Cpn χ st m (C \ {x | SL χ st m a x}) a ∧ ad χ st m (C \ {x | SL χ st m a x}) a = C := by
  have e : ad χ st m (C \ {x | SL χ st m a x}) a = C := by
    ext x; unfold ad
    constructor
    · rintro (h | ⟨k, rfl⟩)
      · exact h.1
      · exact hC.1.sh a ha k
    · intro h; by_cases h1 : SL χ st m a x
      · exact Or.inr h1
      · exact Or.inl ⟨h, h1⟩
  refine ⟨⟨sub_pc hM χ hst hC.1 Set.diff_subset fun x hx k => ⟨hC.1.sh x hx.1 k, fun h => hx.2 (SL_trans hM χ hst h (SL_symm hM χ hst ⟨k, rfl⟩))⟩, ?_⟩, ⟨hC.1.pl a ha, by rw [e]; exact hC⟩, e⟩
  obtain ⟨k, h1, h2⟩ := win_ex hM χ (m := m) (st := st) 0 a
  have h3 : shk χ st m k a ∈ Wn χ m C 0 := (mem_Wn χ).2 ⟨hC.1.sh a ha k, h1, h2⟩
  have h4 : Wn χ m (C \ {x | SL χ st m a x}) 0 = (Wn χ m C 0).erase (shk χ st m k a) := by
    ext x; rw [Finset.mem_erase, mem_Wn, mem_Wn]
    constructor
    · rintro ⟨⟨h5, h6⟩, h7⟩; exact ⟨fun h => h6 (h ▸ ⟨k, rfl⟩), h5, h7⟩
    · rintro ⟨h5, h6, h7⟩
      exact ⟨⟨h6, fun h => h5 (win_ne hM χ ⟨h1, h2⟩ h7 (SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) h)).symm⟩, h7⟩
  rw [h4, Finset.card_erase_of_mem h3, cl_card hM χ hm hst hC 0]
  have := Finset.card_pos.2 ⟨_, h3⟩
  rw [cl_card hM χ hm hst hC 0] at this; omega

end C

end FMSH

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace FMSH

open F1 F16 FUSSPL VIII11M

section D

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {N : Set (ℤ × B)}

include hM hst in
/-- the shift by `i` periods on the list -/
theorem lst_shk {e : ℤ → ℤ × B} (h : Lst χ st m N e) (k i : ℤ) : e (k + i * (m + 1)) = shk χ st m i (e k) := by
  induction i using Int.induction_on with
  | zero => rw [zero_mul, add_zero, sh_zero']
  | succ i ih => rw [show k + (i + 1) * ((m : ℤ) + 1) = k + i * (m + 1) + (m + 1) by ring, h.sh, ih, sh_sh' hM χ hst, add_comm]
  | pred i ih =>
    have h1 := h.sh (k + (-i - 1) * (m + 1))
    rw [show k + (-i - 1) * ((m : ℤ) + 1) + (m + 1) = k + -i * (m + 1) by ring, ih] at h1
    have h2 := congrArg (shk χ st m (-1)) h1
    rw [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at h2
    rw [← h2]; congr 1; ring

theorem lst_mono {e : ℤ → ℤ × B} (h : Lst χ st m N e) {j k : ℤ} (hjk : j ≤ k) : (e j).1 + (k - j) ≤ (e k).1 :=
  time_ge (t := fun k => (e k).1) (fun k => by have := h.lo k; omega) hjk

theorem lst_inj {e : ℤ → ℤ × B} (h : Lst χ st m N e) {j k : ℤ} (hjk : e j = e k) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · have := lst_mono χ h h1.le; rw [hjk] at this; omega
  · exact h1
  · have := lst_mono χ h h1.le; rw [hjk] at this; omega

include hM hst in
/-- **LEMMA 3: the cycle through a given facet** -/
theorem cyc_ex (hm2 : 2 ≤ m) {C : Set (ℤ × B)} {y0 : ℤ × B → V} {f0 : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : Fct χ st m C y0 f0 A) {a : ℤ × B} (ha : a ∈ C) :
    ∃ e y f F, Cyc χ st m (C \ {x | SL χ st m a x}) y0 (ρ cs (f0 a.1) (dv χ a)) e y f F ∧ e 0 = a ∧ F 0 = A ∧ f 0 = f0 ∧ ∀ x ∈ C, y 0 x = y0 x := by
  have hm : 1 ≤ m := by omega
  have hL := LL_big hM χ hm
  have hh := ho2 hM χ
  obtain ⟨hN, hc, eC⟩ := rd_of hM χ hm hst hA.clu ha
  set N := C \ {x | SL χ st m a x} with hNd
  set ν := ρ cs (f0 a.1) (dv χ a) with hν
  have hA' : Fct χ st m (ad χ st m N a) y0 f0 A := by rw [eC]; exact hA
  obtain ⟨hY, hu⟩ := fct_N hM χ hm hst hN hc hA'
  have ν2 : ip M ν ν = 2 := ip_dd χ _ _
  have νN : ∀ x ∈ N, ip M ν (y0 x) = 0 := fun x hx => nor1 hM χ hm hst hN hc hY (hu a.1) hx
  obtain ⟨e, he, he0⟩ := lst_ex hM χ hst hm2 hN hc
  have h1 : ∀ k, ∃ y f A, Fct χ st m (ad χ st m N (e k)) y f A ∧ (∀ x ∈ N, y x = y0 x) ∧ ip M ν (y (e k)) = sg k := fun k =>
    fk_ex hM χ hm hst hN (he.cp k) hY ν2 νN (hu (e k).1) (sg_pm k)
  choose y f F fct same val using h1
  have un : ∀ k {y' f' A'}, Fct χ st m (ad χ st m N (e k)) y' f' A' → (∀ x ∈ N, y' x = y0 x) → ip M ν (y' (e k)) = sg k → A' = F k ∧ f' = f k := fun k y' f' A' h2 h3 h4 =>
    fk_un hM χ hm hst hN (he.cp k) νN h2 (fct k) h3 (same k) (h4.trans (val k).symm) (by rw [h4]; exact sg_ne k)
  have uel : ∀ k, y k (e k) = ρ cs (f k (e k).1) (lv χ (e k)) := fun k => (fct k).el _ _ ((mem_Wn χ).2 ⟨ad_self χ _, le_rfl, by omega⟩)
  have νk : ∀ k, ν = sg k • ρ cs (f k (e k).1) (dv χ (e k)) := by
    intro k
    obtain ⟨a1, a2⟩ := fct_N hM χ hm hst hN (he.cp k) (fct k)
    have h2 := nor_uniq hM χ hm hst hN (he.cp k) a1 (a2 (e k).1) (ν := ν) fun x hx => by rw [same k x hx]; exact νN x hx
    rwa [← uel k, val k] at h2
  have grp : ∀ k, f (k + 1) (e k).1 = f k (e k).1 := by
    intro k
    obtain ⟨y', f', h2, h3⟩ := fct_ex hM χ hm hst (he.cp (k + 1)).2 (f k (e k).1) (e k).1
    obtain ⟨a1, a2⟩ := fct_N hM χ hm hst hN (he.cp (k + 1)) h2
    obtain ⟨b1, b2⟩ := fct_N hM χ hm hst hN (he.cp k) (fct k)
    have h4 : ∀ x ∈ N, y' x = y0 x := win_all hM χ hm hst hN.pc a1 hY (s := (e k).1) fun x hx => by
      rw [a2 _ x hx, h3, ← b2 _ x hx, same k x ((mem_Wn χ).1 hx).1]
    have h5 : ip M ν (y' (e (k + 1))) = sg (k + 1) := by
      have t1 := he.lo k; have t2 := he.hi k
      rw [h2.el (e k).1 _ ((mem_Wn χ).2 ⟨ad_self χ _, by omega, by omega⟩), h3, νk k, map_smul, LinearMap.smul_apply, ip_rho, smul_eq_mul, sg_su]
      have h6 := he.val k 1 hm
      rw [Nat.cast_one, pow_one] at h6
      change sg k * bk χ (e k) (e (k + 1)) = _
      rw [h6]; ring
    rw [← (un (k + 1) h2 h4 h5).2, h3]
  have relv : ∀ k, ∃ κ, Rel χ N (e k) (e (k + 1)) κ ∧ y k (e k) + y (k + 1) (e (k + 1)) = κ.sum fun x r => r • y0 x := by
    intro k
    obtain ⟨κ, h2⟩ := he.rel k
    refine ⟨κ, h2, ?_⟩
    have t1 := he.lo k; have t2 := he.hi k
    rw [uel k, (fct (k + 1)).el (e k).1 _ ((mem_Wn χ).2 ⟨ad_self χ _, by omega, by omega⟩), grp k, ← map_add, h2.2]
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h3, h4, h5⟩ := h2.1 x hx
    rw [map_smul]; change _ = κ x • y0 x
    rw [← same k x h3, (fct k).el (e k).1 x ((mem_Wn χ).2 ⟨Or.inl h3, by omega, by omega⟩)]
  have adk : ∀ k i : ℤ, ad χ st m N (e (k + i * (m + 1))) = ad χ st m N (e k) := fun k i => by rw [lst_shk hM χ hst he, ad_sh hM χ hst]
  have vs : ∀ k i : ℤ, ip M ν (y k (e (k + i * (m + 1)))) = sg (m * i) * sg k := fun k i => by
    rw [lst_shk hM χ hst he, tw_all hM χ hst (fct k).clu.1 (fct k).tw (ad_self χ _), sgv_sg, map_smul, smul_eq_mul, val]
  have sgi : ∀ k i : ℤ, sg (k + i * (m + 1)) = sg (m * i) * sg k * sg i := fun k i => by
    rw [show k + i * ((m : ℤ) + 1) = m * i + k + i by ring, sg_add, sg_add]
  have inj : ∀ j k, F j = F k ↔ (2 * (m + 1) : ℤ) ∣ j - k := by
    intro j k
    constructor
    · intro h2
      have h3 := fct_uniq hM χ hm hst (fct j) (h2 ▸ fct k)
      have h4 : e j ∈ ad χ st m N (e k) := by rw [← h3.1]; exact ad_self χ _
      obtain ⟨i, hi⟩ := h4.resolve_left (cpn_notin hM χ hm hst hN (he.cp j))
      rw [← lst_shk hM χ hst he] at hi
      have h5 := lst_inj χ he hi
      have h6 := h3.2.1 (e j) (ad_self χ _)
      have h7 := val j
      rw [h6, h5, vs, sgi] at h7
      have h8 : sg i = 1 := by
        have a1 := sg_ne (m * i); have a2 := sg_ne k
        exact (mul_left_cancel₀ (mul_ne_zero a1 a2) (by rw [mul_one]; exact h7)).symm
      have h9 : Even i := by
        by_contra h10; unfold sg at h8; rw [if_neg h10] at h8; norm_num at h8
      obtain ⟨l, hl⟩ := h9
      exact ⟨l, by rw [h5, hl]; ring⟩
    · rintro ⟨l, hl⟩
      have e1 : j = k + (2 * l) * (m + 1) := by linarith
      have e2 : ad χ st m N (e j) = ad χ st m N (e k) := by rw [e1, adk]
      refine ((un j (y' := y k) (f' := f k) (A' := F k) (e2 ▸ fct k) (same k) ?_).1).symm
      rw [e1, vs, sgi, show sg (2 * l) = 1 by unfold sg; rw [if_pos (even_two_mul l)], mul_one]
  have all : ∀ D ∈ Fcs χ st m, (∀ x ∈ N, cl χ st m x (y0 x) ∈ D) → ∃ k, D = F k := by
    intro D hD h2
    obtain ⟨C', y', f', h3⟩ := fcs_ex hM χ hm hst hD
    have h4 : ∀ x ∈ N, x ∈ C' ∧ y' x = y0 x := by
      intro x hx
      obtain ⟨b, hb, h5⟩ := (h3.vec _).1 (h2 x hx)
      obtain ⟨k, h6, h7⟩ := (cl_iff hM χ hst).1 h5.symm
      exact ⟨h6 ▸ h3.clu.1.sh b hb k, by rw [h7, h6]; exact tw_all hM χ hst h3.clu.1 h3.tw hb k⟩
    obtain ⟨b, hb, h5⟩ := cl_ad hM χ hm hst hN h3.clu fun x hx => (h4 x hx).1
    obtain ⟨k, rfl⟩ := he.all b hb
    subst h5
    obtain ⟨a1, a2⟩ := fct_N hM χ hm hst hN hb h3
    have h6 := nor_uniq hM χ hm hst hN hb a1 (a2 (e k).1) (ν := ν) fun x hx => by rw [(h4 x hx).2]; exact νN x hx
    rw [← h3.el _ _ ((mem_Wn χ).2 ⟨ad_self χ _, le_rfl, by omega⟩)] at h6
    have h7 := nor_pm χ ν2 h6
    by_cases h8 : ip M ν (y' (e k)) = sg k
    · exact ⟨k, (un k h3 (fun x hx => (h4 x hx).2) h8).1⟩
    · have h9 : ip M ν (y' (e k)) = -sg k := by
        rcases h7 with h | h <;> rcases sg_pm k with h' | h'
        · exact absurd (h.trans h'.symm) h8
        · rw [h, h', neg_neg]
        · rw [h, h']
        · exact absurd (h.trans h'.symm) h8
      refine ⟨k + 1 * (m + 1), (un _ (y' := y') (f' := f') (A' := D) (by rw [adk]; exact h3) (fun x hx => (h4 x hx).2) ?_).1⟩
      rw [sgi, lst_shk hM χ hst he, tw_all hM χ hst h3.clu.1 h3.tw (ad_self χ _), sgv_sg, map_smul, smul_eq_mul, h9, show sg 1 = -1 by unfold sg; rw [if_neg (by decide)]]
      ring
  have h00 := un 0 (y' := y0) (f' := f0) (A' := A) (by rw [he0]; exact hA') (fun _ _ => rfl) (by
    rw [he0, hν, hA'.el a.1 a ((mem_Wn χ).2 ⟨ad_self χ _, le_rfl, by omega⟩), ip_rho]
    rw [show sg 0 = 1 by unfold sg; rw [if_pos (by decide)]]; exact bk_self hM χ a)
  refine ⟨e, y, f, F, ⟨he, fct, same, grp, νN, val, relv, inj, all⟩, he0, h00.1.symm, h00.2.symm, fun x hx => ?_⟩
  have h2 := fct 0
  rw [he0, eC, ← h00.1] at h2
  exact (fct_uniq hM χ hm hst h2 hA).2.1 x hx

end D

end FMSH

end
