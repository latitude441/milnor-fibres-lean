/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FanFacts
public import Library.MilnorSteps.FanSigns
public import Library.MilnorTools.CopiesBridge

@[expose] public section

/-! # The sign rule for linked facets, at every level `m ≥ 1`

SOURCE. The facts (F3) and (F4) of the appendix on the period theorem ("What we use about the fan"). The existing form `PLZ5.linked_flip` is for `2 ≤ m`. Here the level is `1 ≤ m`, and the proof is the same for all levels.

NOTATION. `D = mh + 2` is `Lp χ m`, `h` is `χ.order`, a place is `x = (t, i)`, `⟨y|x⟩ = (d_y, l_x)` is `bk χ y x`, `Wn χ m C s` is the set of the lifts of `C` with times in `[s, s + D - 1]`, and `d_x = (1 - γ) l_x`.
(signs): `⟨y|x⟩ ≤ 0` if `1 ≤ t_x - t_y ≤ h + 1`, and `⟨y|x⟩ = δ` if `t_x = t_y`. (next): `d_b + d_(b₁) = ∑ c_e d_e`, `c_e ≥ 0`, over the lifts `e` of `N` with `t_b < t_e < t_(b₁)`.

HAND PROOF.
1. Place of a wall (`wall_place`). `b` is a lift of the `m`-cluster `C` in a window of `D` times. Let `Π` be the product of the reflections in the `d_e` of the window in the order of the times. Moving the window by `D` steps gives `Π γ = 1` (`turn`).
   Let `u` be dual to `d_b` in the basis of the `d_e` (`dual_ex`). With `Π = Π₁ s_(d_b) Π₂` we get `γ⁻¹ u = Π₁ (u - d_b) = u - Π₁ d_b`, so `(1 - γ) u = -γ Π₁ d_b` is a root (`dual_root`). In each `h` consecutive times there is a place `x` with
   `d_x = ± (1 - γ) u`, and `1 - γ` is injective, so `l_x = ± u`: `⟨b|x⟩ ≠ 0` and `⟨e|x⟩ = 0` for the other lifts `e`.
2. One sign (`coefficient_sign`). `p₁` is the next complement of `p`, `t_a ≤ t_p`, `t_(p₁) ≤ t_a + h + 1`. Take `x` of step 1 with `t_p + 1 ≤ t_x ≤ t_p + h`. By (signs) `⟨p|x⟩ < 0`. Pair (next) with `l_x`: `⟨p₁|x⟩ = -⟨p|x⟩ > 0`, so `t_x ≤ t_(p₁)` by (signs).
   So `1 ≤ t_x - t_a ≤ h + 1` and `⟨a|x⟩ ≤ 0`. Pair the expansions of `d_a` with `l_x`: `k_p ⟨p|x⟩ = ⟨a|x⟩ = k_(p₁) ⟨p₁|x⟩`. So `k_p ≥ 0` and `k_(p₁) ≤ 0`.
3. Near complements (`near_next`). A complement `q` of `N` with `t_b ≤ t_q ≤ t_b + h + 1` is `b` or `b₁`. Otherwise `t_q ≥ t_(b₁)`. Equal times give compatible labels. If `t_q > t_(b₁)`, pair (next) with `l_q`: `⟨b|q⟩ + ⟨b₁|q⟩ = 0` and both are `≤ 0`, so `b` and `q` are compatible.
   In both cases there are `n + 1` pairwise compatible labels, which is impossible.
4. The sign (`sign_rule`). Let `H_(ba) ≠ 0`, `t_a ≤ t_b ≤ t_a + h`, and let `b*` be the lift of the new label in the window from `t_a`. `H'_(b* a) = 0` would give `H_(ba) = 0` by independence, so `t_a ≤ t_(b*) ≤ t_a + h`. If `t_b < t_(b*)`, then `b*` is the next complement of `b` by step 3 and
   `H_(ba) ≥ 0` by step 2, so the row is `≥ 0`. If `t_(b*) < t_b`, then `b` is the next complement of `b*` and `H_(ba) ≤ 0`, so the row is `≤ 0`.
5. The vector (`new_vector`). Insert `d_(b*) = ∑ c_e d_e - d_b` in the expansion of `d_a` over the new facet: `H_(ba) = -H'_(b* a)`, `H_(ea) = H'_(ea) + c_e H'_(b* a)`. The same numbers expand `y_a`, so `H'_(b* a) (y_(b*) + y_b - ∑ c_e y_e) = 0`.
6. The column (`kernel`, `column`). A combination `w` of lifts of `C` in `2D` consecutive times with `∑ w_p d_p = 0` and `∑ w_p y_p = 0` is `0`: with `Z` the lifts in the first `D` times, `∑_Z (w_p + (-1)^m w_(sh p)) y_p = 0`, so `(-1)^m w_(sh p) = -w_p`, and then
   `(1 - γ) ∑_Z w_p d_p = 0`. Apply this to (column `b*` of `G'`) + (column `b` of `G`) - `∑ c_e` (column `e` of `G`); its times are in an interval of `2h + 1 ≤ 2D` times.

INPUTS FROM THE LIBRARY, all proved there for `1 ≤ m`: existence and uniqueness of the second facet at a wall and one sign, not `0`, in each row of `H` (`K1.FIVEFLIPS.flip2`), the existence of the next and the previous complement with (next) (`K1.FIVEFLIPS.next_ex`), and the
expansions of the vectors. Steps 1 to 6 do not use the part of `flip2` that says which sign belongs to which complement.

FIDELITY. The printed words, the fidelity statement and the differences are in the comments of `sign_rule`, `coefficient_sign`, `linked_flip` and `next_facet`. `wall_place`, `near_next` and `kernel` are the lemma on the place of a wall, the sentence that
only `b` and its next complement have a time in `[t_b, t_b + h + 1]`, and the lemma on two consecutive windows; their comments say what they state. No published theorem is a hypothesis.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result.
`linked_flip`, `coefficient_sign`, `next_facet`, `wall_place`, `near_next`, `kernel`: SAME. `sign_rule`: SAME as the part of (F4) on the sign and the vector; the existence of the facet and the columns are in `linked_flip`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace SignRule

open F1 F16 FUSSPL VIII11M FIVEFLIPS PLZ5

section
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D N : Set (ℤ × B)} {y y' y₁ : ℤ × B → (B →₀ ℝ)} {f f' f₁ : ℤ → W} {A A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G H : ℤ × B → ℤ × B → ℝ} {a b b₀ b₁ p p₁ q : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ} {s : ℤ}

/-! ### the place of a wall -/

include hM hm hst in
/-- after `D` steps the elements of a facet differ by `γ`: `f_(s+D) γ = f_s` (step 1) -/
theorem turn (hA : Fct χ st m C y f A) (s : ℤ) (v : V) : ρ cs (f (s + Lp χ m)) (ρ cs (χ.prod false * χ.prod true) v) = ρ cs (f s) v := by
  have hL := L_pos hM χ (m := m)
  have key : ∀ a ∈ Wn χ m C s, ρ cs (f (s + Lp χ m)) (ρ cs (χ.prod false * χ.prod true) (lv χ a)) = ρ cs (f s) (lv χ a) := fun a ha => by
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    have e1 := hA.tw a a1
    have t1 : (shk χ st m 1 a).1 = a.1 + 1 * Lp χ m := rfl
    rw [hA.el (s + Lp χ m) _ ((mem_Wn χ).2 ⟨hA.clu.1.sh a a1 1, by omega, by omega⟩), hA.el s a ha, lv_sh hM χ hm hst, mul_one, zpow_one, sgv_sg, sgv_sg, map_smul] at e1
    exact smul_right_injective V (sg_ne (m : ℤ)) e1
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hA.clu s v
  rw [hc]; simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun a ha => by rw [key a ha]

include hM hm hst in
/-- the vector dual to `d_b` in the basis of the roots of a window (step 1) -/
theorem dual_ex (hD : IsCl χ st m D) (s : ℤ) (b : ℤ × B) : ∃ w : V, ∀ e ∈ Wn χ m D s, ip M (dv χ e) w = if e = b then 1 else 0 := by
  let Φ : V →ₗ[ℝ] ({e // e ∈ Wn χ m D s} → ℝ) := LinearMap.pi fun e => ip M (dv χ e.1)
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine ip_ext cs fun w => ?_
    obtain ⟨c, hc⟩ := d_span hM χ hm hst hD s w
    rw [ip_symm v w, hc, ip_sum' χ, map_zero, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun e he => ?_
    have : ip M (dv χ e) v = 0 := congrFun hv ⟨e, he⟩
    rw [this, mul_zero]
  have dim : Module.finrank ℝ V = Module.finrank ℝ ({e // e ∈ Wn χ m D s} → ℝ) := by
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, cl_card hM χ hm hst hD]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).1 inj fun e => if e.1 = b then 1 else 0
  exact ⟨w, fun e he => congrFun hw ⟨e, he⟩⟩

include hM hm hst in
/-- the vector dual to `d_b` differs from its image under `γ` by a root -/
theorem dual_root (hD : IsCl χ st m D) (hb : b ∈ Wn χ m D s) {w : V} (hw : ∀ e ∈ Wn χ m D s, ip M (dv χ e) w = if e = b then 1 else 0) :
    ∃ β ∈ roots cs, w - ρ cs (χ.prod false * χ.prod true) w = β := by
  obtain ⟨y, f, hA, h1⟩ := fct_ex hM χ hm hst hD (1 : W) s
  obtain ⟨b1, b2, b3⟩ := (mem_Wn χ).1 hb
  have back : ∀ (g : W) (u v : V), ρ cs g u = v → ρ cs g⁻¹ v = u := fun g u v h => by rw [← h, rho_inv]
  have cw : ∀ k : ℕ, (k : ℤ) < Lp χ m → ρ cs (Cs χ D (s + k)) w = if s + k = b.1 then w - dv χ b else w := fun k hk => by
    rw [Cs_apply hM χ hD.1.pl]
    split_ifs with h
    · rw [Finset.sum_eq_single b.2]
      · rw [show ((s + k, b.2) : ℤ × B) = b from Prod.ext h rfl, hw b hb, ite_eq_left rfl, one_smul]
      · intro i hi hne
        rw [hw _ ((mem_Wn χ).2 ⟨by simpa using hi, by dsimp only; omega, by dsimp only; omega⟩), ite_eq_right fun e => hne (congrArg Prod.snd e), zero_smul]
      · intro h2; refine absurd ?_ h2; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [h]; exact b1⟩
    · rw [Finset.sum_eq_zero, sub_zero]
      intro i hi
      rw [hw _ ((mem_Wn χ).2 ⟨by simpa using hi, by dsimp only; omega, by dsimp only; omega⟩), ite_eq_right fun e => h (congrArg Prod.fst e), zero_smul]
  have walk : ∀ k : ℕ, (k : ℤ) ≤ Lp χ m → (s + k ≤ b.1 → ρ cs (f (s + k))⁻¹ w = w) ∧ (b.1 < s + k → ∃ β ∈ roots cs, ρ cs (f (s + k))⁻¹ w = w - β) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => by rw [Nat.cast_zero, add_zero, h1, inv_one, rho_one], fun h => by exfalso; push_cast at h; omega⟩
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      obtain ⟨i1, i2⟩ := ih (by omega)
      have e0 : s + ((k : ℤ) + 1) = s + k + 1 := by ring
      have st1 : ∀ v : V, ρ cs (f (s + ((k : ℤ) + 1)))⁻¹ v = ρ cs (Cs χ D (s + k))⁻¹ (ρ cs (f (s + k))⁻¹ v) := fun v => by
        rw [e0, fct_step hM χ hm hst hA, mul_inv_rev, rho_mul]
      have cwk := cw k (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [st1, i1 (by omega)]
        rw [ite_eq_right (by omega)] at cwk
        exact back _ _ _ cwk
      · rcases lt_or_ge b.1 (s + k) with h2 | h2
        · obtain ⟨β, hβ, e⟩ := i2 h2
          rw [ite_eq_right (by omega)] at cwk
          exact ⟨_, c0_mem cs hβ (Cs χ D (s + k))⁻¹, by rw [st1, e, map_sub, back _ _ _ cwk]⟩
        · rw [ite_eq_left (by omega)] at cwk
          have e2 := back _ _ _ cwk
          rw [map_sub] at e2
          refine ⟨-ρ cs (Cs χ D (s + k))⁻¹ (dv χ b), (F16.Glue.neg_mem_roots_iff cs _).2 (c0_mem cs (dv_root cs χ b) _), ?_⟩
          rw [st1, i1 (by omega), sub_neg_eq_add]; exact sub_eq_iff_eq_add.1 e2
  have hL := L_pos hM χ (m := m)
  obtain ⟨β, hβ, e⟩ := (walk (Lp χ m).toNat (by omega)).2 (by omega)
  refine ⟨β, hβ, ?_⟩
  rw [show s + ((Lp χ m).toNat : ℤ) = s + Lp χ m by omega] at e
  have t := turn hM χ hm hst hA s w
  rw [h1, rho_one] at t
  rw [back _ _ _ t] at e
  rw [e]; abel

include hM hm hst in
/-- **The place of a wall.** `D` is an `m`-cluster, `b` one of its lifts in the window from `s`. In each interval of `h` times there is a place `x` whose vector `l_x` is orthogonal to `d_e` for all other lifts `e` in the window, and not to `d_b`. -/
theorem wall_place (hD : IsCl χ st m D) (hb : b ∈ Wn χ m D s) (u : ℤ) :
    ∃ x, IsPl χ x ∧ u ≤ x.1 ∧ x.1 ≤ u + χ.order - 1 ∧ (∀ e ∈ Wn χ m D s, e ≠ b → bk χ e x = 0) ∧ bk χ b x ≠ 0 := by
  obtain ⟨w, hw⟩ := dual_ex hM χ hm hst hD s b
  obtain ⟨β, hβ, e⟩ := dual_root hM χ hm hst hD hb hw
  obtain ⟨x, ⟨x1, x2, x3, x4⟩, -⟩ := (root_clock cs hM χ u).2 β hβ
  have e1 : w = lv χ x := gam_inj hM χ hm hst (by rw [e, ← x4, dl hM χ x1])
  by_cases h : x.1 ≤ u + χ.order - 1
  · refine ⟨x, x1, x2, h, fun z hz hne => ?_, ?_⟩
    · unfold bk; rw [← e1, hw z hz, ite_eq_right hne]
    · unfold bk; rw [← e1, hw b hb, ite_eq_left rfl]; exact one_ne_zero
  · have t : (dn χ st x).1 = x.1 - χ.order := rfl
    refine ⟨dn χ st x, dn_pl hM χ hst x1, by omega, by omega, fun z hz hne => ?_, ?_⟩
    · unfold bk; rw [lv_dn hM χ hst, ← e1, map_neg, hw z hz, ite_eq_right hne, neg_zero]
    · unfold bk; rw [lv_dn hM χ hst, ← e1, map_neg, hw b hb, ite_eq_left rfl]; norm_num

/-! ### the sign of one coefficient -/

include hM hm hst in
/-- the place `x` of the wall between a complement `p` and the next complement `p₁`: `t_p < t_x ≤ t_(p₁)`, `⟨p|x⟩ < 0 < ⟨p₁|x⟩`, and `⟨e|x⟩ = 0` for the other lifts in the window -/
theorem step_place (hD : IsCl χ st m D) (hp : p ∈ D) (hn : NextCompl χ st m (Rem χ st m D p) p p₁) (hc : ExRel χ (Rem χ st m D p) p p₁ g)
    (hs : s ≤ p.1) (hs₁ : p₁.1 ≤ s + Lp χ m - 1) :
    ∃ x, IsPl χ x ∧ p.1 < x.1 ∧ x.1 ≤ p₁.1 ∧ (∀ e ∈ Rem χ st m D p, s ≤ e.1 → e.1 ≤ s + Lp χ m - 1 → bk χ e x = 0) ∧ bk χ p x < 0 ∧ 0 < bk χ p₁ x := by
  have lo := hn.lo
  have hi := hn.hi
  have hpW : p ∈ Wn χ m D s := (mem_Wn χ).2 ⟨hp, hs, by omega⟩
  obtain ⟨x, x1, x2, x3, x4, x5⟩ := wall_place hM χ hm hst hD hpW (p.1 + 1)
  have z : ∀ e ∈ Rem χ st m D p, s ≤ e.1 → e.1 ≤ s + Lp χ m - 1 → bk χ e x = 0 := fun e he h1 h2 =>
    x4 e ((mem_Wn χ).2 ⟨he.1, h1, h2⟩) fun h => he.2 (h ▸ SL_refl χ e)
  have n1 : bk χ p x < 0 := lt_of_le_of_ne (bk_np hM χ (hD.1.pl p hp) x1 (by omega) (by omega)) x5
  have r : bk χ p x + bk χ p₁ x = 0 := by
    have r2 := congrArg (fun v => ip M v (lv χ x)) hc.rel
    rw [Finsupp.sum] at r2
    rw [map_add, LinearMap.add_apply, ip_sum' χ, Finset.sum_eq_zero] at r2
    · exact r2
    · intro e he
      obtain ⟨e1, e2, e3⟩ := hc.sup e he
      rw [show ip M (dv χ e) (lv χ x) = 0 from z e e1 (by omega) (by omega), mul_zero]
  have n2 : 0 < bk χ p₁ x := by linarith
  refine ⟨x, x1, by omega, ?_, z, n1, n2⟩
  by_contra h
  exact absurd (bk_np hM χ hn.right.1 x1 (by omega) (by omega)) (not_le.2 n2)

include hM hm hst in
/-- **The sign of one coefficient, first part.** -/
theorem coeff_early (hD : IsCl χ st m D) (hp : p ∈ D) (hn : NextCompl χ st m (Rem χ st m D p) p p₁) (hc : ExRel χ (Rem χ st m D p) p p₁ g)
    (ha : IsPl χ a) (h1 : a.1 ≤ p.1) (h2 : p₁.1 ≤ a.1 + χ.order + 1) {k : ℤ × B → ℝ} (hk : dv χ a = ∑ e ∈ Wn χ m D a.1, k e • dv χ e) : 0 ≤ k p := by
  have hL := K1.VIII11M.two_h hM χ hm
  have lo := hn.lo
  obtain ⟨x, x1, x2, x3, z, n1, n2⟩ := step_place hM χ hm hst hD hp hn hc h1 (by omega)
  have e : bk χ a x = k p * bk χ p x := by
    unfold bk; rw [hk, ip_sum' χ]
    refine Finset.sum_eq_single p (fun e he hne => ?_) fun h => absurd ((mem_Wn χ).2 ⟨hp, by omega, by omega⟩) h
    obtain ⟨e1, e2, e3⟩ := (mem_Wn χ).1 he
    rw [show ip M (dv χ e) (lv χ x) = 0 from z e ⟨e1, fun h => hne (SL_win hM χ h (by omega) (by omega)).symm⟩ e2 e3, mul_zero]
  have n3 := bk_np hM χ ha x1 (by omega) (by omega)
  rw [e] at n3
  by_contra h
  exact absurd n3 (not_le.2 (mul_pos_of_neg_of_neg (not_le.1 h) n1))

include hM hm hst in
/-- **The sign of one coefficient, second part.** -/
theorem coeff_late (hD : IsCl χ st m D) (hp : p ∈ D) (hn : NextCompl χ st m (Rem χ st m D p) p p₁) (hc : ExRel χ (Rem χ st m D p) p p₁ g)
    (ha : IsPl χ a) (h1 : a.1 ≤ p.1) (h2 : p₁.1 ≤ a.1 + χ.order + 1) {k : ℤ × B → ℝ}
    (hk : dv χ a = ∑ e ∈ Wn χ m (Add χ st m (Rem χ st m D p) p₁) a.1, k e • dv χ e) : k p₁ ≤ 0 := by
  have hL := K1.VIII11M.two_h hM χ hm
  have lo := hn.lo
  obtain ⟨x, x1, x2, x3, z, n1, n2⟩ := step_place hM χ hm hst hD hp hn hc h1 (by omega)
  have e : bk χ a x = k p₁ * bk χ p₁ x := by
    unfold bk; rw [hk, ip_sum' χ]
    refine Finset.sum_eq_single p₁ (fun e he hne => ?_) fun h => absurd ((mem_Wn χ).2 ⟨mem_add χ p₁, by omega, by omega⟩) h
    obtain ⟨e1, e2, e3⟩ := (mem_Wn χ).1 he
    rcases e1 with e1 | e1
    · rw [show ip M (dv χ e) (lv χ x) = 0 from z e e1 e2 e3, mul_zero]
    · exact absurd (SL_win hM χ e1 (by omega) (by omega)).symm hne
  have n3 := bk_np hM χ ha x1 (by omega) (by omega)
  rw [e] at n3
  by_contra h
  exact absurd n3 (not_le.2 (mul_pos (not_le.1 h) n2))

/-! ### the next complement at every level -/

include hM hm hst in
theorem nc_next' (hC : IsCl χ st m C) (hb : b ∈ C) (hn : IsNext χ st m (Rem χ st m C b) b b₁ c g) :
    NextCompl χ st m (Rem χ st m C b) b b₁ ∧ ExRel χ (Rem χ st m C b) b b₁ g := by
  have hlo := hn.lo
  obtain ⟨-, -, h3⟩ := K1.FIVEFLIPS.flip1 χ hM hm hst C hC b hb
  obtain ⟨k1, ⟨-, k2⟩, k3⟩ := h3 b₁ c g hn
  refine ⟨⟨(cpl_iff hM χ hm hst _ _).1 hn.cpl, (cpl_iff hM χ hm hst _ _).1 hn.cpl₁, by omega, hn.hi, fun q hq h0 h1 => ?_⟩, hn.sup, k3, k2⟩
  rcases k1 q ((cpl_iff hM χ hm hst _ _).2 hq) h0 h1.le with e | e
  · exact e
  · rw [e] at h1; omega

include hM hm hst in
/-- a complement of `D - b` with a time in `[t_b, t_b + h + 1]` is `b` or the next complement -/
theorem near_next (hD : IsCl χ st m D) (hb : b ∈ D) (hn : IsNext χ st m (Rem χ st m D b) b b₁ c g) (hq : IsCl χ st m (Add χ st m (Rem χ st m D b) q)) (h0 : b.1 ≤ q.1) (h1 : q.1 ≤ b.1 + χ.order + 1) :
    q = b ∨ q = b₁ := by
  have hL := K1.VIII11M.two_h hM χ hm
  have ho := ord_pos hM χ
  have pq := hq.1.pl q (mem_add χ q)
  rcases le_or_gt q.1 b₁.1 with h | h
  · exact no_other hM χ hm hst hD hb hn ((cpl_iff hM χ hm hst _ _).2 ⟨pq, hq⟩) h0 h
  exfalso
  have hlo := hn.lo; have hhi := hn.hi
  have hqN := nin hM χ hst hD.1 hb hq
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ hm hst _ _).1 hn.cpl₁
  obtain rfl := c_one hM χ hm hst hD hb hn
  have hbq : bk χ b q = 0 := by
    have r : dv χ b + dv χ b₁ = ∑ e ∈ g.support, g e • dv χ e := by have := hn.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel
    have r2 := congrArg (fun v => ip M v (lv χ q)) r
    have r3 : ip M (∑ e ∈ g.support, g e • dv χ e) (lv χ q) = 0 := by
      rw [ip_sum' χ]
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨e1, e2, e3⟩ := hn.sup e he
      rw [show ip M (dv χ e) (lv χ q) = 0 from cp0 hM χ hq.1 (mem_add χ q) (Or.inl e1) (fun e' => hqN (e' ▸ e1)) (by omega) (by omega), mul_zero]
    rw [r3, map_add, LinearMap.add_apply] at r2
    have n1 := bk_np hM χ (hD.1.pl b hb) pq (by omega) (by omega)
    have n2 := bk_np hM χ p1 pq (by omega) (by omega)
    unfold bk at n1 n2 ⊢; linarith
  have hqD : q ∉ D := fun h' => by
    have h4 : SL χ st m b q := by by_contra h5; exact hqN ⟨h', h5⟩
    have := congrArg Prod.fst (SL_win hM χ h4 (by omega) (by omega)); omega
  have hbW : b ∈ Wn χ m D b.1 := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
  have W0 := (Cmp_def χ).1 (Wn_Cmp hM χ hD.1 b.1)
  have hZ : Cmp χ m b.1 (insert q (Wn χ m D b.1)) := by
    refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨pq, by omega, by omega⟩
      · exact W0.1 x hx
    · rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact absurd rfl hne
      · have y1 := (mem_Wn χ).1 hy'
        by_cases e : y = b
        · subst e; omega
        · exact cp0 hM χ hq.1 (Or.inl ((PERC.rem_win hM χ hbW hy').2 e)) (mem_add χ x) hne.symm (by omega) (by omega)
      · have x1 := (mem_Wn χ).1 hx'
        by_cases e : x = b
        · subst e; exact hbq
        · exact cp0 hM χ hq.1 (mem_add χ y) (Or.inl ((PERC.rem_win hM χ hbW hx').2 e)) hne.symm (by omega) (by omega)
      · exact W0.2 x hx' y hy' hne hle
  have := card_le hM χ hZ
  rw [Finset.card_insert_of_notMem fun h' => hqD ((mem_Wn χ).1 h').1, cl_card hM χ hm hst hD] at this
  omega

include hM hm in
/-- the numbers `c_e` of `d_b + d_(b₁) = ∑ c_e d_e` are unique, by independence -/
theorem ex_uniq' {g' : (ℤ × B) →₀ ℝ} (hC : IsPC χ st m C) (hN : N ⊆ C) (hh : b₁.1 ≤ b.1 + χ.order) (h : ExRel χ N b b₁ g) (h' : ExRel χ N b b₁ g') : g' = g := by
  have hL := K1.VIII11M.two_h hM χ hm
  have key : ∀ u : (ℤ × B) →₀ ℝ, ExRel χ N b b₁ u → ∀ x ∈ u.support, x ∈ Wn χ m C b.1 := fun u hu x hx => by
    obtain ⟨x1, x2, x3⟩ := hu.sup x hx; exact (mem_Wn χ).2 ⟨hN x1, by omega, by omega⟩
  have e : ∀ u : (ℤ × B) →₀ ℝ, ExRel χ N b b₁ u → ∑ x ∈ Wn χ m C b.1, u x • dv χ x = dv χ b + dv χ b₁ := fun u hu => by
    rw [hu.rel, Finsupp.sum]
    exact (Finset.sum_subset (key u hu) fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]).symm
  have hu := uniq_exp hM χ hC ((e g' h').trans (e g h).symm)
  ext x
  by_cases hx : x ∈ Wn χ m C b.1
  · exact hu x hx
  · rw [Finsupp.notMem_support_iff.1 fun h1 => hx (key g' h' x h1), Finsupp.notMem_support_iff.1 fun h1 => hx (key g h x h1)]

/-! ### the matrices at every level -/

include hM hm in
theorem sum_G' (hz : ∀ b ∈ D, ∀ a ∈ C, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → G a b = 0) (hb : b ∈ D) (F : ℤ × B → (B →₀ ℝ)) :
    ∑ a ∈ Hw χ C (b.1 - χ.order), G a b • F a = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • F a := by
  have hL := K1.VIII11M.two_h hM χ hm
  have ho := ord_pos hM χ
  refine Finset.sum_subset (fun a ha => ?_) fun a ha hn => ?_
  · obtain ⟨a1, a2, a3⟩ := (mem_Hw χ).1 ha
    exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    have : a.1 < b.1 - χ.order := by by_contra h; exact hn ((mem_Hw χ).2 ⟨a1, by omega, by omega⟩)
    rw [hz b hb a a1 (by omega) (by omega), zero_smul]

include hM hm in
theorem sum_H' (hz : ∀ a ∈ C, ∀ b ∈ D, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → H b a = 0) (ha : a ∈ C) (F : ℤ × B → (B →₀ ℝ)) :
    ∑ b ∈ Hw χ D a.1, H b a • F b = ∑ b ∈ Wn χ m D a.1, H b a • F b := by
  have hL := K1.VIII11M.two_h hM χ hm
  have ho := ord_pos hM χ
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hn => ?_
  · obtain ⟨a1, a2, a3⟩ := (mem_Hw χ).1 hb
    exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 hb
    have : a.1 + χ.order < b.1 := by by_contra h; exact hn ((mem_Hw χ).2 ⟨a1, by omega, by omega⟩)
    rw [hz a ha b a1 (by omega) (by omega), zero_smul]

include hM hm in
theorem isG' (h : MatG χ m C D G) : IsG χ m C D G := fun b hb => (h.root b hb).trans (sum_G' hM χ hm h.zero hb _)

include hM hm in
theorem isK' (h : MatH χ m C D H) : IsK χ m C D H := fun a ha => (h.root a ha).trans (sum_H' hM χ hm h.zero ha _)

/-! ### the kernel lemma and the new column -/

include hM hm hst in
/-- **The kernel lemma, for every level `m ≥ 1`.** A combination of the lifts of `C` with times in an interval of `2D` times is `0` if the combination of the roots and the combination of the vectors of a facet over `C` are `0`. -/
theorem kernel (hA : Fct χ st m C y f A) {s : ℤ} (w : ℤ × B →₀ ℝ) (hs : ∀ p, w p ≠ 0 → p ∈ C ∧ s ≤ p.1 ∧ p.1 ≤ s + 2 * Lp χ m - 1)
    (h1 : Finsupp.linearCombination ℝ (dv χ) w = 0) (h2 : Finsupp.linearCombination ℝ y w = 0) : w = 0 := by
  have hC := hA.clu.1
  have hL := L_pos hM χ (m := m)
  set Z := Wn χ m C s with hZ
  set σ : ℤ × B → ℤ × B := fun p => shk χ st m 1 p with hσ
  have s1 : ∀ p, (σ p).1 = p.1 + Lp χ m := fun p => by rw [hσ]; dsimp only; rw [sh_fst']; ring
  have inj : Function.Injective σ := fun p q e => by
    have := congrArg (shk χ st m (-1)) e
    simp only [hσ] at this
    rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this
  have dis : Disjoint Z (Z.image σ) := Finset.disjoint_left.2 fun p hp hq => by
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    have a1 := ((mem_Wn χ).1 hp).2
    have a2 := ((mem_Wn χ).1 hq').2
    rw [s1] at a1; omega
  have sup : w.support ⊆ Z ∪ Z.image σ := fun p hp => by
    obtain ⟨b1, b2, b3⟩ := hs p (Finsupp.mem_support_iff.1 hp)
    by_cases h : p.1 ≤ s + Lp χ m - 1
    · exact Finset.mem_union_left _ ((mem_Wn χ).2 ⟨b1, b2, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨shk χ st m (-1) p, (mem_Wn χ).2 ⟨hC.sh p b1 _, by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩, ?_⟩)
      simp only [hσ]; rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
  have key : ∀ F : ℤ × B → V, Finsupp.linearCombination ℝ F w = ∑ p ∈ Z, (w p • F p + w (σ p) • F (σ p)) := fun F => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset w sup (fun p r => r • F p) (fun p _ => zero_smul ℝ _), Finset.sum_union dis, Finset.sum_image fun p _ q _ e => inj e,
      ← Finset.sum_add_distrib]
  have hcmp := Wn_Cmp hM χ hC s
  rw [key] at h1 h2
  have e1 : ∀ p ∈ Z, w p + sg (m : ℤ) * w (σ p) = 0 := by
    refine l_zero hM χ hcmp (fun p => w p + sg (m : ℤ) * w (σ p)) ?_
    have h3 : ρ cs (f s) (∑ p ∈ Z, (w p + sg (m : ℤ) * w (σ p)) • lv χ p) = 0 := by
      rw [map_sum, ← h2]
      refine Finset.sum_congr rfl fun p hp => ?_
      have e : y (σ p) = sg (m : ℤ) • y p := by rw [← sgv_sg]; exact hA.tw p ((mem_Wn χ).1 hp).1
      rw [map_smul, ← hA.el s p hp, e]; module
    have h4 := congrArg (ρ cs (f s)⁻¹) h3
    rwa [rho_inv, map_zero] at h4
  have e2 : ∑ p ∈ Z, w p • dv χ p = 0 := by
    refine gam_inj hM χ hm hst (cs := cs) ?_
    rw [map_zero, sub_zero, ← h1, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e : dv χ (σ p) = sg (m : ℤ) • ρ cs (χ.prod false * χ.prod true) (dv χ p) := by
      simp only [hσ]; rw [dv_sh hM χ hst, mul_one, sgv_sg, zpow_one]
    have e' : w p = -(sg (m : ℤ) * w (σ p)) := by linarith [e1 p hp]
    rw [e, map_smul, smul_smul, mul_comm (w (σ p)), show sg (m : ℤ) * w (σ p) = -w p by linarith, neg_smul, sub_eq_add_neg]
  have e3 := d_zero hM χ hcmp (fun p => w p) e2
  ext p
  by_contra h
  rcases Finset.mem_union.1 (sup (Finsupp.mem_support_iff.2 h)) with hp | hp
  · exact h (e3 p hp)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have := e1 q hq
    rw [e3 q hq, zero_add] at this
    exact h ((mul_eq_zero.1 this).resolve_left (sg_ne _))

variable {D₁ : Set (ℤ × B)} {G₁ : ℤ × B → ℤ × B → ℝ}

include hM hm hst in
/-- the column of the new vertex, for every level `m ≥ 1` (step 6): `kernel` for the difference of the two sides, whose lifts have times in an interval of `2h + 1 ≤ 2D` times -/
theorem column (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hE : Fct χ st m D₁ y₁ f₁ E) (h₁ : Linked χ st m A E)
    (hG : IsG χ m C D G) (hG₁ : IsG χ m C D₁ G₁) {b q : ℤ × B} (hb : b ∈ D) (hq : q ∈ D₁) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) {S : Finset (ℤ × B)} {g : ℤ × B → ℝ}
    (hS : ∀ e ∈ S, e ∈ D ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) (rel : dv χ b + dv χ q = ∑ e ∈ S, g e • dv χ e) (vec : y₁ q = (∑ e ∈ S, g e • y' e) - y' b) {a : ℤ × B} (ha : a ∈ C) :
    G₁ (lif χ st m (q.1 - Lp χ m + 1) a) q = -G (lif χ st m (b.1 - Lp χ m + 1) a) b + ∑ e ∈ S, g e * G (lif χ st m (e.1 - Lp χ m + 1) a) e := by
  have hL := K1.VIII11M.two_h hM χ hm
  have hh := ord_pos hM χ
  have h1 := lk_ml1 hM χ hm hst hA hA' h
  have h2 := lk_ml1 hM χ hm hst hA hE h₁
  have hC := hA.clu.1
  have mm : max b.1 q.1 ≤ min b.1 q.1 + χ.order := by omega
  have mb : b.1 ≤ max b.1 q.1 ∧ q.1 ≤ max b.1 q.1 ∧ min b.1 q.1 ≤ b.1 ∧ min b.1 q.1 ≤ q.1 := by omega
  have rng : ∀ {e p : ℤ × B}, e ∈ D → min b.1 q.1 ≤ e.1 → e.1 ≤ max b.1 q.1 → tb χ m C G e p ≠ 0 → p ∈ C ∧ max b.1 q.1 - 2 * Lp χ m + 1 ≤ p.1 ∧ p.1 ≤ max b.1 q.1 - 2 * Lp χ m + 1 + 2 * Lp χ m - 1 :=
    fun {e p} he e1 e2 h3 => by
      obtain ⟨h4, h5⟩ := LVONEM.tb_supp χ h3
      have := G_rng hM χ hC h1 hA'.clu.1.pl hG he h4 h5
      exact ⟨((mem_Wn χ).1 h4).1, by omega, by omega⟩
  have w0 : tb χ m C G₁ q + tb χ m C G b - ∑ e ∈ S, g e • tb χ m C G e = 0 := by
    refine kernel hM χ hm hst hA (s := max b.1 q.1 - 2 * Lp χ m + 1) _ (fun p hp => ?_) ?_ ?_
    · by_cases c1 : tb χ m C G₁ q p = 0
      · by_cases c2 : tb χ m C G b p = 0
        · rw [Finsupp.sub_apply, Finsupp.add_apply, c1, c2, add_zero, zero_sub, Finsupp.finsetSum_apply] at hp
          obtain ⟨e, he, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 hp)
          rw [Finsupp.smul_apply, smul_eq_mul] at h3
          obtain ⟨e1, e2, e3⟩ := hS e he
          exact rng e1 e2 e3 (right_ne_zero_of_mul h3)
        · exact rng hb mb.2.2.1 mb.1 c2
      · obtain ⟨h4, h5⟩ := LVONEM.tb_supp χ c1
        have := G_rng hM χ hC h2 hE.clu.1.pl hG₁ hq h4 h5
        exact ⟨((mem_Wn χ).1 h4).1, by omega, by omega⟩
    · rw [map_sub, map_add, map_sum, LVONEM.lc_tb, LVONEM.lc_tb, ← hG₁ q hq, ← hG b hb, add_comm, rel, sub_eq_zero]
      exact Finset.sum_congr rfl fun e he => by rw [map_smul, LVONEM.lc_tb, ← hG e (hS e he).1]
    · rw [map_sub, map_add, map_sum, LVONEM.lc_tb, LVONEM.lc_tb, ← G_vec hM χ hm hst hA hE h₁ hG₁ hq, ← G_vec hM χ hm hst hA hA' h hG hb, vec, sub_add_cancel, sub_eq_zero]
      exact Finset.sum_congr rfl fun e he => by rw [map_smul, LVONEM.lc_tb, ← G_vec hM χ hm hst hA hA' h hG (hS e he).1]
  have h3 := congrArg (LVONEM.lam χ st m a) w0
  rw [map_zero, map_sub, map_add, map_sum, LVONEM.lam_tb hM χ hst hC ha, LVONEM.lam_tb hM χ hst hC ha] at h3
  have h4 : ∑ e ∈ S, LVONEM.lam χ st m a (g e • tb χ m C G e) = ∑ e ∈ S, g e * G (lif χ st m (e.1 - Lp χ m + 1) a) e :=
    Finset.sum_congr rfl fun e _ => by rw [map_smul, LVONEM.lam_tb hM χ hst hC ha, smul_eq_mul]
  rw [h4] at h3; linarith

/-! ### the sign rule -/

include hM hm hst in
/-- the cluster of a second facet at the wall of `b` that is linked with `A`: its new label is not a label of `D` -/
theorem wall_form (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hb : b ∈ D)
    (hE : Fct χ st m N y₁ f₁ E) (hl : Linked χ st m A E) (h2 : E ≠ A') (h3 : A' \ {cl χ st m b (y' b)} ⊆ E) :
    (∃ q ∉ D, N = Add χ st m (Rem χ st m D b) q) ∧ ∀ x ∈ Rem χ st m D b, y₁ x = y' x := by
  have hD := hA'.clu
  have hR := rem_pc hM χ hst hD.1 b
  have both : ∀ x ∈ Rem χ st m D b, x ∈ N ∧ y₁ x = y' x := fun x hx => by
    have hv : cl χ st m x (y' x) ∈ A' \ {cl χ st m b (y' b)} := ⟨(hA'.vec _).2 ⟨x, hx.1, rfl⟩, fun e => by
      obtain ⟨k, hk, -⟩ := (VIII11M.cl_iff hM χ hst).1 (Set.mem_singleton_iff.1 e).symm
      exact hx.2 ⟨k, hk⟩⟩
    obtain ⟨a, ha, e⟩ := (hE.vec _).1 (h3 hv)
    obtain ⟨k, hk, hy⟩ := (VIII11M.cl_iff hM χ hst).1 e.symm
    exact ⟨by rw [hk]; exact hE.clu.1.sh a ha k, by rw [hy, hk, tw_all hM χ hst hE.clu.1 hE.tw ha]⟩
  refine ⟨?_, fun x hx => (both x hx).2⟩
  have hne : ¬ N ⊆ D := fun h' => by
    obtain rfl : N = D := Set.Subset.antisymm h' (hE.clu.2 hD.1 h')
    exact h2 (LVONEM.same_fct hM χ hm hst hA hE hl hA' h)
  obtain ⟨q₀, hq₀, hq₁⟩ := Set.not_subset.1 hne
  obtain ⟨k, k1, k2⟩ := win_ex hM χ (st := st) (m := m) b.1 q₀
  set q := shk χ st m k q₀ with hq
  have hqE : q ∈ N := hE.clu.1.sh _ hq₀ k
  have hqD : q ∉ D := fun h' => hq₁ (by
    have := hD.1.sh _ h' (-k); rw [hq, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this; exact this)
  have hbW : b ∈ Wn χ m D b.1 := (mem_Wn χ).2 ⟨hb, by omega, by have := L_pos hM χ (m := m); omega⟩
  have asub : Add χ st m (Rem χ st m D b) q ⊆ N := by
    rintro x (hx | ⟨j, rfl⟩)
    · exact (both x hx).1
    · exact hE.clu.1.sh _ hqE j
  have pc : IsPC χ st m (Add χ st m (Rem χ st m D b) q) := by
    refine ⟨fun x hx => hE.clu.1.pl x (asub hx), ?_, fun x hx y hy => hE.clu.1.cp x (asub hx) y (asub hy)⟩
    rintro x (hx | hx) j
    · exact Or.inl (hR.sh x hx j)
    · exact Or.inr (SL_trans hM χ hst hx ⟨j, rfl⟩)
  have hcl : IsCl χ st m (Add χ st m (Rem χ st m D b) q) := by
    refine cl_of_card hM χ hm hst pc b.1 ?_
    rw [PERC.wn_add hM χ hbW ⟨k1, k2⟩]
    unfold PERC.Ex
    rw [Finset.card_insert_of_notMem fun h' => hqD ((mem_Wn χ).1 (Finset.mem_erase.1 h').2).1, Finset.card_erase_add_one hbW, cl_card hM χ hm hst hD]
  exact ⟨q, hqD, Set.Subset.antisymm (hcl.2 hE.clu.1 asub) asub⟩

variable {b' : ℤ × B} {K₁ : ℤ × B → ℤ × B → ℝ}

include hM hm hst in
/-- the vector of the new vertex, from the two expansions of `d_a` and of `y_a` (step 5) -/
theorem new_vector (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D H) (hb : b ∈ D) (hb' : b' ∉ D)
    (hE : Fct χ st m (Add χ st m (Rem χ st m D b) b') y₁ f₁ E) (hl : Linked χ st m A E) (hK₁ : IsK χ m C (Add χ st m (Rem χ st m D b) b') K₁)
    (old : ∀ e ∈ Rem χ st m D b, y₁ e = y' e) (ha : a ∈ C) (hbW : b ∈ Wn χ m D a.1) (w1 : a.1 ≤ b'.1) (w2 : b'.1 ≤ a.1 + Lp χ m - 1) (hne : K₁ b' a ≠ 0)
    (sup : ∀ e ∈ g.support, e ∈ Rem χ st m D b ∧ a.1 ≤ e.1 ∧ e.1 ≤ a.1 + Lp χ m - 1) (rel : dv χ b + dv χ b' = g.sum fun e r => r • dv χ e) :
    y₁ b' = (g.sum fun e r => r • y' e) - y' b := by
  set S := (Wn χ m D a.1).erase b with hS
  have hW : Wn χ m (Add χ st m (Rem χ st m D b) b') a.1 = insert b' S := PERC.wn_add hM χ hbW ⟨w1, w2⟩
  have hb'S : b' ∉ S := fun h4 => hb' ((mem_Wn χ).1 (Finset.mem_of_mem_erase h4)).1
  have gs : ∀ F : ℤ × B → V, (g.sum fun e r => r • F e) = ∑ e ∈ S, g e • F e := fun F =>
    Finsupp.sum_of_support_subset g (fun e he => by
      obtain ⟨p1, p2, p3⟩ := sup e he
      exact Finset.mem_erase.2 ⟨fun h5 => p1.2 (h5 ▸ SL_refl χ e), (mem_Wn χ).2 ⟨p1.1, p2, p3⟩⟩) _ fun e _ => zero_smul ℝ _
  have hSR : ∀ e ∈ S, e ∈ Rem χ st m D b := fun e he => (PERC.rem_win hM χ hbW (Finset.mem_of_mem_erase he)).2 (Finset.ne_of_mem_erase he)
  set k := K₁ b' a with hk
  have R1 : dv χ a = k • dv χ b' + ∑ e ∈ S, K₁ e a • dv χ e := by rw [hK₁ a ha, hW, Finset.sum_insert hb'S]
  have Y1 : y a = k • y₁ b' + ∑ e ∈ S, K₁ e a • y' e := by
    rw [LVONEM.K_vec hM χ hm hst hA hE hl hK₁ ha, hW, Finset.sum_insert hb'S]
    congr 1
    exact Finset.sum_congr rfl fun e he => by rw [old e (hSR e he)]
  have Y2 : y a = (∑ e ∈ S, H e a • y' e) + H b a • y' b := by
    rw [LVONEM.K_vec hM χ hm hst hA hA' h hK ha, ← Finset.sum_erase_add _ _ hbW]
  have U := uniq_exp hM χ hA'.clu.1 (s := a.1) (u := fun x => H x a) (v := fun x => if x = b then -k else K₁ x a + k * g x) (by
    rw [← hK a ha, ← Finset.sum_erase_add _ _ hbW, ite_eq_left rfl, R1, show dv χ b' = (∑ e ∈ S, g e • dv χ e) - dv χ b by rw [← gs, ← rel]; abel, smul_sub, Finset.smul_sum]
    have : ∑ x ∈ S, (if x = b then -k else K₁ x a + k * g x) • dv χ x = (∑ x ∈ S, K₁ x a • dv χ x) + ∑ x ∈ S, k • g x • dv χ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx), add_smul, mul_smul]
    rw [this, neg_smul]; abel)
  have Ub : H b a = -k := by simpa using U b hbW
  have Ue : ∑ e ∈ S, H e a • y' e = (∑ e ∈ S, K₁ e a • y' e) + k • ∑ e ∈ S, g e • y' e := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have := U e (Finset.mem_of_mem_erase he)
    rw [this, ite_eq_right (Finset.ne_of_mem_erase he), add_smul, mul_smul]
  refine smul_right_injective V hne ?_
  dsimp only
  rw [gs, smul_sub]
  rw [Y1, Ue, Ub, neg_smul] at Y2
  have := add_right_cancel (a := k • y₁ b') (b := ∑ e ∈ S, K₁ e a • y' e) (c := k • (∑ e ∈ S, g e • y' e) - k • y' b) (by rw [Y2]; abel)
  exact this

include hM hm hst in
/-- **The sign rule in the fact (F4), for every level `m ≥ 1`.**
STATED. `(A, A')` is linked, `b ∈ D` a lift of a vertex of `A'`, `H = H^(A,A')`, and `E ≠ A'` a facet that is linked with `A` and contains the vertices of `A'` other than that of `b`. Then there are a place `b'` and numbers `c_e` such that `E` is over `N ∪ {b'}`, has the vectors
of `A'` over `N`, and has the vector `∑ c_e y_e - y_b` at `b'`. Either the row `b` of `H` is `≥ 0`, `b'` is the next complement of `b` and `c` belongs to `d_b + d_(b')`, or the row is `≤ 0`, `b'` is the previous complement and `c` belongs to `d_(b') + d_b`.
HAND PROOF. Steps 3, 4 and 5 of the header.
FIDELITY. The vector is in the statement for every `m`: two facets over the cluster of `N ∪ {b'}` contain the vertices over `N`, and at `m = 1` the next and the previous complement of `b` have the same label. Without the vector the statement at `m = 1` would only say that the row has one sign.
Existence, uniqueness and the column are in `linked_flip`. That each row of `H` has one sign and is not `0` is an input (fact (F2)). -/
theorem sign_rule (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hH : MatH χ m C D H) (hb : b ∈ D)
    (hF : E ∈ Fcs χ st m) (hl : Linked χ st m A E) (h2 : E ≠ A') (h3 : A' \ {cl χ st m b (y' b)} ⊆ E) :
    ∃ b' y₁ f₁ c, Fct χ st m (Add χ st m (Rem χ st m D b) b') y₁ f₁ E ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ b' = (c.sum fun e r => r • y' e) - y' b ∧
      ((RowNN χ m C H b ∧ NextCompl χ st m (Rem χ st m D b) b b' ∧ ExRel χ (Rem χ st m D b) b b' c) ∨
        (RowNP χ m C H b ∧ NextCompl χ st m (Rem χ st m D b) b' b ∧ ExRel χ (Rem χ st m D b) b' b c)) := by
  obtain ⟨D₁, y₁, f₁, hE⟩ := fcs_ex hM χ hm hst hF
  obtain ⟨⟨q, hq, rfl⟩, old⟩ := wall_form hM χ hm hst hA hA' h hb hE hl h2 h3
  have hL := K1.VIII11M.two_h hM χ hm
  have ho := ord_pos hM χ
  have iK := isK' hM χ hm hH
  obtain ⟨G₀, hG₀⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨-, F⟩ := K1.FIVEFLIPS.flip2 χ hM hm hst C y f A D y' f' A' G₀ H hA hA' h hG₀ iK
  obtain ⟨-, sgn, nz, -⟩ := F b hb
  -- a nonzero entry of the row
  obtain ⟨a, ha, h0, h1, hne⟩ : ∃ a ∈ C, 0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ χ.order ∧ H b a ≠ 0 := by
    by_contra hc
    push Not at hc
    have hz : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → H b a = 0 := fun a ha k0 k1 => by
      by_cases k2 : b.1 - a.1 ≤ χ.order
      · exact hc a ha k0 k2
      · exact hH.zero a ha b hb (by omega) k1
    exact nz ⟨fun a ha k0 k1 => (hz a ha k0 k1).ge, fun a ha k0 k1 => (hz a ha k0 k1).le⟩
  have pa := hA.clu.1.pl a ha
  have hbW : b ∈ Wn χ m D a.1 := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
  -- the lift of the new label in the window from `t_a`
  obtain ⟨b', hsl, w1, w2⟩ : ∃ b', SL χ st m q b' ∧ a.1 ≤ b'.1 ∧ b'.1 ≤ a.1 + Lp χ m - 1 := ⟨_, lif_SL χ a.1 q, lif_win hM χ a.1 q⟩
  rw [← LVONEM.add_SL hM χ hst (Rem χ st m D b) hsl] at hE
  have hb'D : b' ∉ D := fun h' => hq (by obtain ⟨k, hk⟩ := SL_symm hM χ hst hsl; rw [hk]; exact hA'.clu.1.sh _ h' k)
  obtain ⟨K₁, hK₁⟩ := K_ex hM χ hm hst hE.clu C
  have ex1 := hK₁ a ha
  have hW : Wn χ m (Add χ st m (Rem χ st m D b) b') a.1 = insert b' ((Wn χ m D a.1).erase b) := PERC.wn_add hM χ hbW ⟨w1, w2⟩
  have hne1 : K₁ b' a ≠ 0 := fun h3 => hne (by
    rw [hW, Finset.sum_insert (fun h4 => hb'D ((mem_Wn χ).1 (Finset.mem_of_mem_erase h4)).1), h3, zero_smul, zero_add] at ex1
    have e2 : ∑ x ∈ Wn χ m D a.1, H x a • dv χ x = ∑ x ∈ Wn χ m D a.1, (if x = b then 0 else K₁ x a) • dv χ x := by
      rw [← iK a ha, ex1, ← Finset.sum_erase_add _ _ hbW, ite_eq_left rfl, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
    have := uniq_exp hM χ hA'.clu.1 (u := fun x => H x a) (v := fun x => if x = b then 0 else K₁ x a) e2 b hbW
    simpa using this)
  obtain ⟨r1, r2⟩ := K_rng hM χ hE.clu.1 (lk_ml1 hM χ hm hst hA hE hl) hK₁ ha ((mem_Wn χ).2 ⟨mem_add χ b', w1, w2⟩) hne1
  obtain ⟨⟨b₁, c₁, g₁, n1⟩, -⟩ := K1.FIVEFLIPS.next_ex χ hM hm hst hA'.clu hb
  have lo1 := n1.lo
  rcases le_or_gt b.1 b'.1 with t | t
  · -- the new label is later: it is the next complement
    obtain rfl : b' = b₁ := (near_next hM χ hm hst hA'.clu hb n1 hE.clu t (by omega)).resolve_left fun e => hb'D (e ▸ hb)
    obtain ⟨k1, k2⟩ := nc_next' hM χ hm hst hA'.clu hb n1
    have pos := coeff_early hM χ hm hst hA'.clu hb k1 k2 pa (by omega) (by omega) (k := fun x => H x a) (iK a ha)
    have vec := new_vector hM χ hm hst hA hA' h iK hb hb'D hE hl hK₁ old ha hbW w1 w2 hne1 (fun e he => by obtain ⟨p1, p2, p3⟩ := k2.sup e he; exact ⟨p1, by omega, by omega⟩) k2.rel
    exact ⟨b', y₁, f₁, g₁, hE, old, vec, Or.inl ⟨sgn.resolve_right fun hr => hne (le_antisymm (hr a ha h0 (by omega)) pos), k1, k2⟩⟩
  · -- the new label is earlier: `b` is its next complement
    have eR := rem_add χ hM hst hA'.clu hb hE.clu
    have eA : Add χ st m (Rem χ st m D b) b = D := add_rem χ hA'.clu.1 hb
    obtain ⟨⟨b₂, c₂, g₂, n2⟩, -⟩ := K1.FIVEFLIPS.next_ex χ hM hm hst hE.clu (mem_add χ b')
    obtain rfl : b = b₂ := (near_next hM χ hm hst hE.clu (mem_add χ b') n2 (by rw [eR, eA]; exact hA'.clu) t.le (by omega)).resolve_left fun e => hb'D (e ▸ hb)
    obtain ⟨k1, k2⟩ := nc_next' hM χ hm hst hE.clu (mem_add χ b') n2
    have neg := coeff_late hM χ hm hst hE.clu (mem_add χ b') k1 k2 pa (by omega) (by omega) (k := fun x => H x a) (by rw [eR, eA]; exact iK a ha)
    rw [eR] at k1 k2
    have vec := new_vector hM χ hm hst hA hA' h iK hb hb'D hE hl hK₁ old ha hbW w1 w2 hne1 (fun e he => by obtain ⟨p1, p2, p3⟩ := k2.sup e he; exact ⟨p1, by omega, by omega⟩) (by rw [add_comm]; exact k2.rel)
    exact ⟨b', y₁, f₁, g₂, hE, old, vec, Or.inr ⟨sgn.resolve_left fun hr => hne (le_antisymm neg (hr a ha h0 (by omega))), k1, k2⟩⟩

end

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **The sign of one coefficient, for every level `m ≥ 1`.**
STATED. `N` is a set of lifts of all but one label of an `m`-cluster, `b` a complement and `b₁` the next complement. `a` is a place with `t_a ≤ t_b` and `t_(b₁) ≤ t_a + h + 1`. In the expansion of `d_a` in the roots of the lifts of `N ∪ {b}` with times in `[t_a, t_a + D - 1]` the coefficient of
`d_b` is `≥ 0`. In that for `N ∪ {b₁}` the coefficient of `d_(b₁)` is `≤ 0`.
HAND PROOF. Steps 1 and 2 of the header.
FIDELITY. `p`, `p₁` of the text are `b`, `b₁`. The text says "the expansion"; here the claim is for each family `k` of coefficients (they are unique by independence). `N` is a shift-stable set of lifts (`IsPC`), and `b ∉ N` is written out. `W` is irreducible and finite, `χ` is any two-colouring, and `st` is the
map `i ↦ i*`. The bound `h + 1` is sharp: with `h + 2` the statement is false: take `W` of type `A_1`, so `h = 2`, `N` empty and places `b`, `b₁`, `a` with the times `0`, `2`, `-2`; then `d_a = -d_b`. -/
theorem coefficient_sign (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (N : Set (ℤ × B)) (b b₁ : ℤ × B) (hN : IsPC χ st m N) (hb : b ∉ N) (hn : NextCompl χ st m N b b₁)
    (a : ℤ × B) (ha : IsPl χ a) (h1 : a.1 ≤ b.1) (h2 : b₁.1 ≤ a.1 + χ.order + 1) :
    (∀ k : ℤ × B → ℝ, dv χ a = ∑ e ∈ Wn χ m (Add χ st m N b) a.1, k e • dv χ e → 0 ≤ k b) ∧
    (∀ k : ℤ × B → ℝ, dv χ a = ∑ e ∈ Wn χ m (Add χ st m N b₁) a.1, k e • dv χ e → k b₁ ≤ 0) := by
  have eR : Rem χ st m (Add χ st m N b) b = N := by
    ext x; constructor
    · rintro ⟨hx | hx, h⟩
      · exact hx
      · exact absurd hx h
    · refine fun hx => ⟨Or.inl hx, fun ⟨k, hk⟩ => hb ?_⟩
      have := hN.sh x hx (-k); rwa [hk, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
  have hC := hn.left.2
  have hbC : b ∈ Add χ st m N b := mem_add χ b
  obtain ⟨⟨b₂, c, g, n1⟩, -⟩ := K1.FIVEFLIPS.next_ex χ hM hm hst hC hbC
  obtain ⟨k1, k2⟩ := nc_next' hM χ hm hst hC hbC n1
  obtain rfl : b₁ = b₂ := by
    have l1 := hn.lo
    refine (near_next hM χ hm hst hC hbC n1 (by rw [eR]; exact hn.right.2) l1.le (by have := hn.hi; omega)).resolve_left fun e => ?_
    rw [e] at l1; omega
  refine ⟨fun k hk => coeff_early hM χ hm hst hC hbC k1 k2 ha h1 h2 hk, fun k hk => ?_⟩
  exact coeff_late hM χ hm hst hC hbC k1 k2 ha h1 h2 (by rw [eR]; exact hk)

/-- **The fact (F4), for every level `m ≥ 1`.**
STATED. Let `(A, A')` be linked, `C` and `D` their clusters, `y'` the vectors of `A'`, `G = G^(A,A')`, `H = H^(A,A')`, `b ∈ D` and `N = D - b`. The row `b` of `H` is `≥ 0` or `≤ 0`, not both. There are a place `q` and numbers `c_e` such that: if the row is `≥ 0`, then `q` is the next complement of `b`; if it is
`≤ 0`, then `q` is the previous complement; `c` is the family of (next) for `b` and `q`. The facet `E` over `N ∪ {q}` with the vectors of `A'` over `N` and the vector `∑ c_e y_e - y_b` at `q` is `(A' - [b; y_b]) ∪ [q; y_q]`, it is linked with `A`, `E ≠ A'`, and it is the only facet with these properties.
The column `q` of `G^(A,E)` is the negative of the column `b` of `G` plus `∑ c_e` times the column `e`, and the other columns agree.
HAND PROOF. Steps 3 to 6 of the header, with existence and uniqueness from the complete simplicial fan: a wall is in exactly two maximal cones.
FIDELITY. The statement is `PLZ5.linked_flip` with `1 ≤ m` in the place of `2 ≤ m`, nothing else changed. The text writes `b*` for `q` and `B`, `B'` for `A'`, `E`. The entry of a matrix for two labels is the entry of the lifts `a`, `x` with `0 ≤ t_x - t_a ≤ D - 1`. The statement speaks
of facets, not of cones: that linked pairs give the maximal cones is the fact (F1). Existence, uniqueness and the one sign of the row come from `K1.FIVEFLIPS.flip2`. -/
theorem linked_flip (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hl : Linked χ st m A A')
    (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (hA : Fct χ st m C y f A) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (hA' : Fct χ st m D y' f' A')
    (G H : ℤ × B → ℤ × B → ℝ) (hG : MatG χ m C D G) (hH : MatH χ m C D H) (b : ℤ × B) (hb : b ∈ D) :
    (RowNN χ m C H b ∨ RowNP χ m C H b) ∧ ¬ (RowNN χ m C H b ∧ RowNP χ m C H b) ∧
    ∃ (q : ℤ × B) (c : (ℤ × B) →₀ ℝ) (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
      (RowNN χ m C H b → NextCompl χ st m (Rem χ st m D b) b q ∧ ExRel χ (Rem χ st m D b) b q c) ∧
      (RowNP χ m C H b → NextCompl χ st m (Rem χ st m D b) q b ∧ ExRel χ (Rem χ st m D b) q b c) ∧
      Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ q = (c.sum fun e r => r • y' e) - y' b ∧
      E ∈ Fcs χ st m ∧ E = (A' \ {cl χ st m b (y' b)}) ∪ {cl χ st m q (y₁ q)} ∧ E ≠ A' ∧ Linked χ st m A E ∧
      (∀ E' ∈ Fcs χ st m, Linked χ st m A E' → E' ≠ A' → A' \ {cl χ st m b (y' b)} ⊆ E' → E' = E) ∧
      ∀ G₁, MatG χ m C (Add χ st m (Rem χ st m D b) q) G₁ →
        (∀ e ∈ Rem χ st m D b, ∀ a ∈ C, G₁ (lif χ st m (e.1 - Lp χ m + 1) a) e = G (lif χ st m (e.1 - Lp χ m + 1) a) e) ∧
        ∀ a ∈ C, G₁ (lif χ st m (q.1 - Lp χ m + 1) a) q = -G (lif χ st m (b.1 - Lp χ m + 1) a) b + c.sum fun e r => r * G (lif χ st m (e.1 - Lp χ m + 1) a) e := by
  have iG := isG' hM χ hm hG
  have iK := isK' hM χ hm hH
  obtain ⟨-, F⟩ := K1.FIVEFLIPS.flip2 χ hM hm hst C y f A D y' f' A' G H hA hA' hl iG iK
  obtain ⟨⟨E, ⟨e1, e2, e3, e4⟩, eu⟩, s1, s2, -⟩ := F b hb
  refine ⟨s1, s2, ?_⟩
  -- the sign rule gives the new label, the sign and the vector
  obtain ⟨q, y₁, f₁, c, hE, old, vec, side⟩ := sign_rule hM χ hm hst hA hA' hl hH hb e1 e2 e3 e4
  -- the times and the relation, in both cases
  obtain ⟨t1, t2, sup, rel⟩ : q.1 ≤ b.1 + χ.order ∧ b.1 ≤ q.1 + χ.order ∧ (∀ e ∈ c.support, e ∈ D ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) ∧ dv χ b + dv χ q = c.sum fun e r => r • dv χ e := by
    have ho := ord_pos hM χ
    rcases side with ⟨-, k, kc⟩ | ⟨-, k, kc⟩
    · have l1 := k.lo; have l2 := k.hi
      exact ⟨l2, by omega, fun e he => by obtain ⟨p1, p2, p3⟩ := kc.sup e he; exact ⟨p1.1, by omega, by omega⟩, kc.rel⟩
    · have l1 := k.lo; have l2 := k.hi
      exact ⟨by omega, l2, fun e he => by obtain ⟨p1, p2, p3⟩ := kc.sup e he; exact ⟨p1.1, by omega, by omega⟩, by rw [add_comm]; exact kc.rel⟩
  refine ⟨q, c, y₁, f₁, E, fun h => ?_, fun h => ?_, hE, old, vec, e1, exch hM χ hst hA' hb hE old, e3, e2, fun E' u1 u2 u3 u4 => eu E' ⟨u1, u2, u3, u4⟩, fun G₁ hG₁ => ⟨fun e he a ha => ?_, fun a ha => column hM χ hm hst hA hA' hl hE e2 iG (isG' hM χ hm hG₁) hb (mem_add χ q) t1 t2 sup rel vec ha⟩⟩
  · rcases side with ⟨hr, k⟩ | ⟨hr, k⟩
    · exact k
    · exact absurd ⟨h, hr⟩ s2
  · rcases side with ⟨hr, k⟩ | ⟨hr, k⟩
    · exact absurd ⟨hr, h⟩ s2
    · exact k
  · refine uniq_exp hM χ hA.clu.1 (u := fun a => G₁ a e) (v := fun a => G a e) ?_ _ (lif_mem hM χ hA.clu.1 (e.1 - Lp χ m + 1) ha)
    rw [← isG' hM χ hm hG₁ e (Or.inl he), ← iG e he.1]

/-- **The last sentence of the fact (F3), for every level `m ≥ 1`.**
STATED. `A` is a facet over the `m`-cluster `C` with the vectors `y`, `b ∈ C`, `b₁` is the next complement of `b`, and `c` is the family of (next). There is a facet over `(C - b) ∪ {b₁}` with the vectors of `A` over `C - b` and the vector `∑ c_e y_e - y_b` at `b₁`.
HAND PROOF. `1 - γ` is injective, so (next) holds with `l` in the place of `d`. Let `A = [C, u]` for the window from `t_b`. The facet over the new cluster with the same `u` and the same window has the vectors `u l_e = y_e` and `u l_(b₁) = ∑ c_e y_e - y_b`.
FIDELITY. The Lean proof is another one: `linked_flip` for the linked pair `(A, A)`, where `H = 1` and the row `b` is `≥ 0`. -/
theorem next_facet (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : Fct χ st m C y f A) (b b₁ : ℤ × B) (hb : b ∈ C)
    (c : (ℤ × B) →₀ ℝ) (hn : NextCompl χ st m (Rem χ st m C b) b b₁) (hc : ExRel χ (Rem χ st m C b) b b₁ c) :
    ∃ y₁ f₁ E, Fct χ st m (Add χ st m (Rem χ st m C b) b₁) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m C b, y₁ e = y e) ∧ y₁ b₁ = (c.sum fun e r => r • y e) - y b := by
  classical
  have ho := ord_pos hM χ
  have hG : MatG χ m C C fun a b => if a = b then 1 else 0 := by
    refine ⟨fun b hb => ?_, fun b _ a _ h _ => ite_eq_right fun e => by rw [e] at h; omega⟩
    rw [Finset.sum_eq_single b (fun a _ h => by rw [ite_eq_right h, zero_smul]) fun h => absurd (by unfold Hw; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ]; exact ⟨⟨⟨by omega, by omega⟩, trivial⟩, hb⟩) h,
      ite_eq_left rfl, one_smul]
  have hH : MatH χ m C C fun b a => if b = a then 1 else 0 := by
    refine ⟨fun a ha => ?_, fun a _ b _ h _ => ite_eq_right fun e => by rw [e] at h; omega⟩
    rw [Finset.sum_eq_single a (fun b _ h => by rw [ite_eq_right h, zero_smul]) fun h => absurd (by unfold Hw; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ]; exact ⟨⟨⟨by omega, by omega⟩, trivial⟩, ha⟩) h,
      ite_eq_left rfl, one_smul]
  obtain ⟨-, -, q, c', y₁, f₁, E, r1, -, hE, old, new, -⟩ := linked_flip cs hM χ m hm st hst A A (lk_self hM χ hm hst hA) C y f hA C y f hA _ _ hG hH b hb
  obtain ⟨k, kc⟩ := r1 fun a _ _ _ => by dsimp only; split_ifs <;> norm_num
  obtain ⟨⟨b₂, c₂, g₂, n2⟩, -⟩ := K1.FIVEFLIPS.next_ex χ hM hm hst hA.clu hb
  have same : ∀ x, NextCompl χ st m (Rem χ st m C b) b x → x = b₂ := fun x hx => by
    have l1 := hx.lo
    refine (near_next hM χ hm hst hA.clu hb n2 hx.right.2 l1.le (by have := hx.hi; omega)).resolve_left fun e => ?_
    rw [e] at l1; omega
  obtain rfl : b₁ = q := (same b₁ hn).trans (same q k).symm
  obtain rfl : c' = c := ex_uniq' hM χ hm (N := Rem χ st m C b) hA.clu.1 (fun x hx => hx.1) hn.hi hc kc
  exact ⟨y₁, f₁, E, hE, old, new⟩

end SignRule
