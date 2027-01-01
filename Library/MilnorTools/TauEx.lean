/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConjPow

@[expose] public section

/-!
# The sign of an entry of the inverse transition matrix at level one

HAND PROOF. (1) `tau_ex`: `g s_i g⁻¹` acts as the reflection in the root `g α_i`. (2) `rem_SL`, `add_SL`: when a label is removed from a set of lifts, or added to it, the result depends only on the class of the label under the period shift.
(3) `K_sgn`. Let `C` and `D` be linked clusters of level one, let `b ∈ D`, and let `q` be the other complement of `D ∖ {b}`, with `t_b + 2 ≤ t_q ≤ t_b + h`. Lift `D` and its flip to the window of times that starts at 0. This gives a flip of two clusters of one period.
The entry `K_ba` is 0, or it is the coefficient of the same lifts in one period. The known sign law of a flip in one period (`DSHSIGN.unitProof_DSHSIGN`) gives the sign of this coefficient from the position of `a` between `b` and `q`.
(4) `arith` translates the position back to the times of level one: the lifts into the window `[0, h+1]` differ from the given times by shifts with few possible values, and each case is linear arithmetic. So `K_ba ≥ 0` if `t_q ≤ t_a + h + 1`, and `K_ba ≤ 0` if not.
(5) The global part of the sign law says that the row of `b` has one sign.

FIDELITY. This is a support file. It states no printed result of the paper. The sign law of a flip in one period is used as a proved result of the library.
-/

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

namespace LVONEM

open F1 F16 FUSSPL VIII11M FIVEFLIPS

open DSHSIGN (zD InMs IsR)

section

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "OM" => VIII11J.om M

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {G K : ℤ × B → ℤ × B → ℝ}

theorem tau_ex (g : W) (i : B) : ∃ τ : W, ∀ v, ρ cs τ v = DSHGAL.sr M (ρ cs g (simpleRoot i)) v := by
  refine ⟨g * cs.simple i * g⁻¹, fun v => ?_⟩
  rw [rho_mul, rho_mul, rho_simple, map_sub, map_smul, rho_inv']
  have : ip M (simpleRoot i) (ρ cs g⁻¹ v) = ip M (ρ cs g (simpleRoot i)) v := by rw [← ip_rho cs g, rho_inv']
  rw [this]; rfl

include hM hst in
theorem rem_SL (C : Set (ℤ × B)) {b b' : ℤ × B} (h : SL χ st m b b') : Rem χ st m C b' = Rem χ st m C b := by
  ext x
  exact and_congr_right fun _ => not_congr ⟨fun h' => SL_trans hM χ hst h h', fun h' => SL_trans hM χ hst (SL_symm hM χ hst h) h'⟩

include hM hst in
theorem add_SL (N : Set (ℤ × B)) {b b' : ℤ × B} (h : SL χ st m b b') : Add χ st m N b' = Add χ st m N b := by
  ext x
  exact or_congr_right ⟨fun h' => SL_trans hM χ hst h h', fun h' => SL_trans hM χ hst (SL_symm hM χ hst h) h'⟩

/-- the arithmetic of the sign rule: times of the lifts in the window `[0, h+1]` -/
theorem arith {h ta T Tq a' b' q' ka kb kq : ℤ} (h0 : 2 ≤ h) (ea : a' = ta + ka * (h + 2)) (eb : b' = T + kb * (h + 2)) (eq : q' = Tq + kq * (h + 2)) (a1 : 0 ≤ a') (a2 : a' ≤ h + 1) (b1 : 0 ≤ b') (b2 : b' ≤ h + 1)
    (q1 : 0 ≤ q') (q2 : q' ≤ h + 1) (r1 : 0 ≤ T - ta) (r2 : T - ta ≤ h) (s1 : T + 2 ≤ Tq) (s2 : Tq ≤ T + h) :
    (Tq ≤ ta + h + 1 → (b' < q' ∧ ¬ (min b' q' < a' ∧ a' ≤ max b' q')) ∨ (¬ b' < q' ∧ (min b' q' < a' ∧ a' ≤ max b' q'))) ∧
    (ta + h + 1 < Tq → (b' < q' ∧ (min b' q' < a' ∧ a' ≤ max b' q')) ∨ (¬ b' < q' ∧ ¬ (min b' q' < a' ∧ a' ≤ max b' q'))) := by
  obtain ⟨u, rfl⟩ : ∃ u, kb = ka + u := ⟨kb - ka, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, kq = ka + v := ⟨kq - ka, by ring⟩
  have e1 : b' - a' = T - ta + u * (h + 2) := by rw [ea, eb]; ring
  have e2 : q' - a' = Tq - ta + v * (h + 2) := by rw [ea, eq]; ring
  have u1 : u = 0 ∨ u = -1 := by
    have a1 : u < 1 := by by_contra h; have h := not_lt.1 h; nlinarith
    have a2 : -2 < u := by by_contra h; have h := not_lt.1 h; nlinarith
    omega
  have v1 : v = 0 ∨ v = -1 ∨ v = -2 := by
    have a1 : v < 1 := by by_contra h; have h := not_lt.1 h; nlinarith
    have a2 : -3 < v := by by_contra h; have h := not_lt.1 h; nlinarith
    omega
  rcases u1 with rfl | rfl <;> rcases v1 with rfl | rfl | rfl <;> constructor <;> intro hh <;> omega

include hM hst in
/-- **THE SIGN RULE AT THE LEVEL ONE.** `b ∈ D`, `q` another complement of `D - b` with `t_b + 2 ≤ t_q ≤ t_b + h`. The entry `K_ba` is `≥ 0` if `t_q ≤ t_a + h + 1` and `≤ 0` if not; and the row of `b` has one sign. -/
theorem K_sgn (hC : IsCl χ st 1 C) (hD : IsCl χ st 1 D) (hK : IsK χ 1 C D K) {b q : ℤ × B} (hb : b ∈ D) (hq : IsCl χ st 1 (Add χ st 1 (Rem χ st 1 D b) q)) (h1 : b.1 + 2 ≤ q.1) (h2 : q.1 ≤ b.1 + χ.order) :
    (∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), (q.1 ≤ a.1 + χ.order + 1 → 0 ≤ K b a) ∧ (a.1 + χ.order + 1 < q.1 → K b a ≤ 0)) ∧
      ((∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), 0 ≤ K b a) ∨ ∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), K b a ≤ 0) := by
  have hL := L1 χ
  have hh := PERC.two_h hM χ
  have hω := VIII11J.om_fw (cs := cs)
  set b' := lif χ st 1 0 b with hb'
  set q' := lif χ st 1 0 q with hq'
  have wb : 0 ≤ b'.1 ∧ b'.1 ≤ 0 + Lp χ 1 - 1 := lif_win hM χ (st := st) (m := 1) 0 b
  have wq : 0 ≤ q'.1 ∧ q'.1 ≤ 0 + Lp χ 1 - 1 := lif_win hM χ (st := st) (m := 1) 0 q
  have hbD := lif_mem hM χ (st := st) hD.1 0 hb
  have eR := rem_SL hM χ hst D (lif_SL χ (st := st) (m := 1) 0 b)
  have eA := add_SL hM χ hst (Rem χ st 1 D b) (lif_SL χ (st := st) (m := 1) 0 q)
  have hqD : q' ∉ D := fun h => by
    obtain ⟨k, hk⟩ := SL_symm hM χ hst (lif_SL χ (st := st) (m := 1) 0 q)
    have h3 : q ∈ D := by rw [hk]; exact hD.1.sh _ h k
    have h4 : SL χ st 1 b q := by by_contra h5; exact nin hM χ hst hD.1 hb hq ⟨h3, h5⟩
    have := congrArg Prod.fst (SL_win hM χ h4 (by omega) (by omega)); omega
  have eW : Wn χ 1 (Add χ st 1 (Rem χ st 1 D b) q) 0 = insert q' ((Wn χ 1 D 0).erase b') := by
    rw [← eA, ← eR]; exact PERC.wn_add hM χ (st := st) hbD wq
  have hf : DSHGAL.IsFlip χ OM (Wn χ 1 D 0) (Wn χ 1 (Add χ st 1 (Rem χ st 1 D b) q) 0) b' q' :=
    ⟨wn_cl hM χ hst hD, wn_cl hM χ hst hq, hbD, fun h => hqD ((mem_Wn χ).1 h).1, eW⟩
  obtain ⟨pt, glob⟩ := DSHSIGN.unitProof_DSHSIGN.2.2.2.2 B W M cs hM χ OM hω _ _ _ _ hf
  have ent : ∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), K b a = 0 ∨ (0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ χ.order ∧ K b a = zD χ OM (Wn χ 1 D 0) (lif χ st 1 0 a) b') := fun a ha => by
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    have hbW : b ∈ Wn χ 1 D a.1 := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
    by_cases h0 : K b a = 0
    · exact Or.inl h0
    have hml : Ml1 χ 1 C D := fun c hc e he h0 h5 => le_antisymm (bk_np hM χ (hC.1.pl c hc) (hD.1.pl e he) (by omega) (by omega)) (bk_nn hM χ hst (hC.1.pl c hc) (hD.1.pl e he) (by omega) (by omega))
    have hr := K_rng hM χ hD.1 hml hK a1 hbW h0
    refine Or.inr ⟨hr.1, hr.2, ?_⟩
    set k := -((a.1 - 0) / Lp χ 1) with hk
    have e1 : lif χ st 1 0 a = shk χ st 1 k a := rfl
    have e2 := K_sh hM χ le_rfl hst hC.1 hD.1 hK k a1 hbW
    have e3 := K_zD hM χ hst hC hD hK (a := shk χ st 1 k a) (by rw [← e1]; exact lif_mem hM χ hC.1 0 a1) (b := shk χ st 1 k b)
      ((mem_Wn χ).2 ⟨hD.1.sh b hb k, by rw [sh_fst', sh_fst']; omega, by rw [sh_fst', sh_fst']; omega⟩) (by rw [sh_fst', sh_fst']; omega)
    have e4 : lif χ st 1 0 (shk χ st 1 k b) = b' := lif_eq hM χ hst (SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) (lif_SL χ 0 b)) wb
    rw [← e2, e3, e4, e1]
  have sgE : DSHSIGN.sg b' q' = 1 ∧ b'.1 < q'.1 ∨ DSHSIGN.sg b' q' = -1 ∧ ¬ b'.1 < q'.1 := by
    unfold DSHSIGN.sg; by_cases h : b'.1 < q'.1
    · exact Or.inl ⟨if_pos h, h⟩
    · exact Or.inr ⟨if_neg h, h⟩
  constructor
  · intro a ha
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    rcases ent a ha with h0 | ⟨r1, r2, e⟩
    · rw [h0]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    have wa := lif_win hM χ (st := st) (m := 1) 0 a
    have p1 := pt (lif χ st 1 0 a) (hC.1.pl _ ((mem_Wn χ).1 (lif_mem hM χ hC.1 0 a1)).1) wa.1 (by omega)
    rw [← e] at p1
    have ar := arith (ta := a.1) (T := b.1) (Tq := q.1) (a' := (lif χ st 1 0 a).1) (b' := b'.1) (q' := q'.1) (ka := -((a.1 - 0) / Lp χ 1)) (kb := -((b.1 - 0) / Lp χ 1)) (kq := -((q.1 - 0) / Lp χ 1)) hh
      (by rw [← hL]; rfl) (by rw [← hL]; rfl) (by rw [← hL]; rfl) wa.1 (by omega) wb.1 (by omega) wq.1 (by omega) r1 r2 h1 h2
    unfold InMs at p1
    constructor
    · intro hh1
      rcases ar.1 hh1 with ⟨l1, l2⟩ | ⟨l1, l2⟩ <;> rcases sgE with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · have := p1.2 l2; rw [s1] at this; linarith
      · exact absurd l1 s2
      · exact absurd s2 l1
      · have := p1.1 l2; rw [s1] at this; linarith
    · intro hh1
      rcases ar.2 (by omega) with ⟨l1, l2⟩ | ⟨l1, l2⟩ <;> rcases sgE with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · have := p1.1 l2; rw [s1] at this; linarith
      · exact absurd l1 s2
      · exact absurd s2 l1
      · have := p1.2 l2; rw [s1] at this; linarith
  · obtain ⟨R, hR, -⟩ := (DSHSIGN.unitProof_DSHSIGN.2.2.1 B W M cs hM χ OM hω _ _ (wn_cl hM χ hst hC) (wn_cl hM χ hst hD)).1
    obtain ⟨R', hR', -⟩ := (DSHSIGN.unitProof_DSHSIGN.2.2.1 B W M cs hM χ OM hω _ _ (wn_cl hM χ hst hC) (wn_cl hM χ hst hq)).1
    obtain ⟨τ, hτ⟩ := tau_ex (cs := cs) (DSHGAL.kk χ (Wn χ 1 D 0) b'.1.toNat) b'.2
    obtain ⟨g1, g2, g3⟩ := glob _ (wn_cl hM χ hst hC) R R' τ hR hR' hτ
    have fin : (∀ a ∈ Wn χ 1 C 0, 0 ≤ DSHSIGN.sg b' q' * zD χ OM (Wn χ 1 D 0) a b') ∨ ∀ a ∈ Wn χ 1 C 0, DSHSIGN.sg b' q' * zD χ OM (Wn χ 1 D 0) a b' ≤ 0 :=
      g1.elim (fun h => Or.inl (g2 h).2) fun h => Or.inr (g3 h).2
    have tr : ∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), K b a = 0 ∨ (lif χ st 1 0 a ∈ Wn χ 1 C 0 ∧ K b a = zD χ OM (Wn χ 1 D 0) (lif χ st 1 0 a) b') := fun a ha =>
      (ent a ha).imp id fun h => ⟨lif_mem hM χ hC.1 0 ((mem_Wn χ).1 ha).1, h.2.2⟩
    rcases fin with fin | fin <;> rcases sgE with ⟨s1, -⟩ | ⟨s1, -⟩ <;> rw [s1] at fin
    · left; intro a ha; rcases tr a ha with h0 | ⟨h0, h3⟩
      · exact h0.ge
      · have := fin _ h0; rw [← h3] at this; linarith
    · right; intro a ha; rcases tr a ha with h0 | ⟨h0, h3⟩
      · exact h0.le
      · have := fin _ h0; rw [← h3] at this; linarith
    · right; intro a ha; rcases tr a ha with h0 | ⟨h0, h3⟩
      · exact h0.le
      · have := fin _ h0; rw [← h3] at this; linarith
    · left; intro a ha; rcases tr a ha with h0 | ⟨h0, h3⟩
      · exact h0.ge
      · have := fin _ h0; rw [← h3] at this; linarith

end

end LVONEM
