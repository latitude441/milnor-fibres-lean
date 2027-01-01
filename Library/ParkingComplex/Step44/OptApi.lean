/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Vert

@[expose] public section

/-!
# The levels are a partition of the almost positive roots

HAND PROOF. The level `i` is `R^(i/2)` of the negatives of the white simple roots for `i` even, and
`R^((i-1)/2)` of the black simple roots for `i` odd. In terms of the walks `w_k(t)` from `-α_t` to
`-α_(t')`: `a` is in the level `i` exactly when `a = w_i(t)` for a node `t` for which the step
colour at `i` is white (`l1_mem_lev_iff`), because `R` moves two places forward on such a walk.

(1) The levels are sets of almost positive roots, as `R` maps this set to itself. (2) Each almost
positive root `a` is `w_k(t)` for some `t` and `k ≤ h + 1`. If the step colour is white, `a` is in
the level `k`. If it is black, use the reversed walk: `a = w_(h+1-k)(t')`, where the step colour is
white. (3) Let `a = w_i(t_1) = w_j(t_2)` with both step colours white. By the theorem on equal terms
of walks, `i = j`, or the walks are reversed and `i + j = h + 1`; but the reversal changes the step
colour, so the second case is not possible (`levels_part`). (4) `R` maps the level `i` onto the
level `i + 2` by definition. As the walk ends in `-α_(t')`, the level `h + 2` is the level `0` and
the level `h + 3` is the level `1` (`levels_shift`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace OptApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Two positions later, the same step colour. -/
theorem l1_stepCol_add_two (b : Bool) (k : ℕ) :
    (if (k + 2) % 2 = 0 then b else !b) = (if k % 2 = 0 then b else !b) := by
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The step colour flips from one position to the next. -/
theorem l1_stepCol_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  split_ifs <;> first | (exfalso; omega) | simp

theorem l1_rphi_walk [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (k : ℕ)
    (hk : (if k % 2 = 0 then χ.colour t else !χ.colour t) = false) :
    Rphi χ (F20.qWalk (Bridge.to20 χ) t k) = F20.qWalk (Bridge.to20 χ) t (k + 2) :=
  F20.OrbApi.Rphi_fwd cs (Bridge.to20 χ) t k hk

/-- `w_0(t) = -α_t` (the walk's first equation). -/
theorem l1_walk_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) :
    F20.qWalk (Bridge.to20 χ) t 0 = -simpleRoot t :=
  rfl

theorem l1_walk_one [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    F20.qWalk (Bridge.to20 χ) t 1 = simpleRoot t :=
  F20.TauApi.qWalk_one cs (Bridge.to20 χ) t

/-- Along a white step colour at `r`: `w_{2m + r}(t) = R^m w_r(t)`. -/
theorem l1_walk_iter [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (r : ℕ)
    (hr : (if r % 2 = 0 then χ.colour t else !χ.colour t) = false) (m : ℕ) :
    F20.qWalk (Bridge.to20 χ) t (2 * m + r) = (Rphi χ)^[m] (F20.qWalk (Bridge.to20 χ) t r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : (if (2 * m + r) % 2 = 0 then χ.colour t else !χ.colour t) = false := by
      have h2 : (2 * m + r) % 2 = r % 2 := by omega
      rw [h2]
      exact hr
    rw [Function.iterate_succ_apply', ← ih, l1_rphi_walk cs χ t (2 * m + r) hc]
    congr 1
    omega

/-- THE LEVELS ARE WALK POSITIONS (every `i`; no irreducibility): `a ∈ Π^(i)` iff `a = w_i(t)` for a start `t` whose
step colour `e_i(t)` is white (`i` even: `t` white, `w_i(t) = R^{i/2}(-α_t)`; `i` odd: `t` black,
`w_i(t) = R^{i/2}(α_t)`). -/
theorem l1_mem_lev_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ)
    (a : B →₀ ℝ) :
    a ∈ lev χ i ↔ ∃ t, (if i % 2 = 0 then χ.colour t else !χ.colour t) = false ∧
      F20.qWalk (Bridge.to20 χ) t i = a := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · have h0 : 2 * m % 2 = 0 := by omega
    have hd : 2 * m / 2 = m := by omega
    have hc : ∀ t, (if 2 * m % 2 = 0 then χ.colour t else !χ.colour t) = χ.colour t :=
      fun t => ite_eq_left h0
    have hr : ∀ t, χ.colour t = false → (if 0 % 2 = 0 then χ.colour t else !χ.colour t) = false :=
      fun t ht => (ite_eq_left (Nat.zero_mod 2)).trans ht
    have hw : ∀ t, χ.colour t = false →
        F20.qWalk (Bridge.to20 χ) t (2 * m) = (Rphi χ)^[m] (-simpleRoot t) := by
      intro t ht
      have h := l1_walk_iter cs χ t 0 (hr t ht) m
      rw [Nat.add_zero, l1_walk_zero] at h
      exact h
    simp only [hc]
    unfold lev
    rw [ite_eq_left h0, hd]
    constructor
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, hw j hj⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-simpleRoot t, ⟨t, ht, rfl⟩, (hw t ht).symm⟩
  · have h1 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have hd : (2 * m + 1) / 2 = m := by omega
    have hc : ∀ t, (if (2 * m + 1) % 2 = 0 then χ.colour t else !χ.colour t) = !χ.colour t :=
      fun t => ite_eq_right h1
    have hb : ∀ t, ((!χ.colour t) = false ↔ χ.colour t = true) := by
      intro t
      cases χ.colour t <;> simp
    have hr : ∀ t, χ.colour t = true → (if 1 % 2 = 0 then χ.colour t else !χ.colour t) = false := by
      intro t ht
      rw [ite_eq_right (by omega : ¬ 1 % 2 = 0), ht]
      rfl
    have hw : ∀ t, χ.colour t = true →
        F20.qWalk (Bridge.to20 χ) t (2 * m + 1) = (Rphi χ)^[m] (simpleRoot t) := by
      intro t ht
      have h := l1_walk_iter cs χ t 1 (hr t ht) m
      rw [l1_walk_one] at h
      exact h
    simp only [hc, hb]
    unfold lev
    rw [ite_eq_right h1, hd]
    constructor
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, hw j hj⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨simpleRoot t, ⟨t, ht, rfl⟩, (hw t ht).symm⟩

theorem l1_image_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ) :
    Rphi χ '' lev χ i = lev χ (i + 2) := by
  ext a
  rw [Set.mem_image, l1_mem_lev_iff cs χ (i + 2) a]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (l1_mem_lev_iff cs χ i x).1 hx
    exact ⟨t, (l1_stepCol_add_two _ i).trans ht, (l1_rphi_walk cs χ t i ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' := (l1_stepCol_add_two _ i).symm.trans ht
    exact ⟨_, (l1_mem_lev_iff cs χ i _).2 ⟨t, ht', rfl⟩, l1_rphi_walk cs χ t i ht'⟩

theorem l1_opp_opp [Finite W] (cs : CoxeterSystem M W) (t : B) :
    opp cs Set.univ (opp cs Set.univ t) = t :=
  (F20.Glue.opp_univ_involutive cs).1 t

theorem l1_colour_opp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) :
    χ.colour (opp cs Set.univ t) = (if χ.order % 2 = 0 then χ.colour t else !χ.colour t) := by
  have hcc := F20.Glue.lemmaCC cs hirr (Bridge.to20 χ)
  rcases Nat.mod_two_eq_zero_or_one χ.order with h0 | h1
  · rw [ite_eq_left h0]
    exact hcc.1.1 (Nat.even_iff.2 h0) t
  · rw [ite_eq_right (by omega : ¬ χ.order % 2 = 0)]
    have hne : χ.colour (opp cs Set.univ t) ≠ χ.colour t := hcc.2.1.1 (Nat.odd_iff.2 h1) t
    exact F20.PathApi.bool_eq_not_of_ne hne

/-- Reversal flips the step colour: `e_{h+1-k}(ι t) = !e_k(t)` for `k ≤ h + 1`. -/
theorem l1_stepCol_rev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) (k : ℕ) (hk : k ≤ χ.order + 1) :
    (if (χ.order + 1 - k) % 2 = 0 then χ.colour (opp cs Set.univ t) else !χ.colour (opp cs Set.univ t)) =
      !(if k % 2 = 0 then χ.colour t else !χ.colour t) := by
  rw [l1_colour_opp cs hirr χ t]
  rcases Nat.mod_two_eq_zero_or_one χ.order with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one k with k0 | k0
  · rw [ite_eq_right (by omega : ¬ (χ.order + 1 - k) % 2 = 0), ite_eq_left h0, ite_eq_left k0]
  · rw [ite_eq_left (by omega : (χ.order + 1 - k) % 2 = 0), ite_eq_left h0,
      ite_eq_right (by omega : ¬ k % 2 = 0), Bool.not_not]
  · rw [ite_eq_left (by omega : (χ.order + 1 - k) % 2 = 0), ite_eq_right (by omega : ¬ χ.order % 2 = 0),
      ite_eq_left k0]
  · rw [ite_eq_right (by omega : ¬ (χ.order + 1 - k) % 2 = 0), ite_eq_right (by omega : ¬ χ.order % 2 = 0),
      ite_eq_right (by omega : ¬ k % 2 = 0)]

theorem l1_walk_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t t' : B) (k k' : ℕ) (hk : k ≤ χ.order + 1) (hk' : k' ≤ χ.order + 1) :
    F20.qWalk (Bridge.to20 χ) t k = F20.qWalk (Bridge.to20 χ) t' k' ↔
      (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' = χ.order + 1) :=
  F20.OrbApi.walk_eq_iff cs hirr (Bridge.to20 χ) (F32.Glue.hred20 cs hirr (Bridge.to20 χ)) (F32.Glue.hsc20 cs)
    t t' k k' hk hk'

theorem l1_walk_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) :
    F20.qWalk (Bridge.to20 χ) t (χ.order + 1) = -simpleRoot (opp cs Set.univ t) :=
  F20.OrbApi.walk_end cs hirr (Bridge.to20 χ) (F32.Glue.hred20 cs hirr (Bridge.to20 χ)) (F32.Glue.hsc20 cs) t

theorem l1_walk_end_succ [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) :
    F20.qWalk (Bridge.to20 χ) t (χ.order + 2) = -simpleRoot (opp cs Set.univ t) :=
  F20.OrbApi.walk_end_succ cs hirr (Bridge.to20 χ) (F32.Glue.hred20 cs hirr (Bridge.to20 χ))
    (F32.Glue.hsc20 cs) t

theorem l1_walk_cover [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ F20.qWalk (Bridge.to20 χ) t (j - 1) = a :=
  F20.PathApi.walk_cover cs hirr (Bridge.to20 χ) (F32.Glue.hred20 cs hirr (Bridge.to20 χ)) (F32.Glue.hsc20 cs)

/-- `Π^(h+2) = Π^(0) = -Π_w`: `w_{h+2}(t) = -α_{ι t}`, and `e_h(t)` is the colour of `ι t`. -/
theorem l1_lev_top0 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : lev χ (χ.order + 2) = lev χ 0 := by
  ext a
  rw [l1_mem_lev_iff cs χ _ a, Bridge.mem_lev_zero]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨opp cs Set.univ t, ?_, l1_walk_end_succ cs hirr χ t⟩
    rw [l1_colour_opp cs hirr χ t]
    exact (l1_stepCol_add_two _ _).symm.trans ht
  · rintro ⟨j, hj, rfl⟩
    refine ⟨opp cs Set.univ j, ?_, ?_⟩
    · rw [l1_stepCol_add_two, ← l1_colour_opp cs hirr χ, l1_opp_opp]
      exact hj
    · rw [l1_walk_end_succ cs hirr χ, l1_opp_opp]

/-- `Π^(h+3) = Π^(1) = Π_b`: `R w_{h+1}(t) = R(-α_{ι t}) = α_{ι t}` with `ι t` black. -/
theorem l1_lev_top1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : lev χ (χ.order + 1 + 2) = lev χ 1 := by
  ext a
  rw [l1_mem_lev_iff cs χ _ a, Bridge.mem_lev_one]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht1 : (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false :=
      (l1_stepCol_add_two _ _).symm.trans ht
    have hb : χ.colour (opp cs Set.univ t) = true := by
      have h2 := ht1
      rw [l1_stepCol_succ, ← l1_colour_opp cs hirr χ t] at h2
      revert h2
      cases χ.colour (opp cs Set.univ t) <;> simp
    refine ⟨opp cs Set.univ t, hb, ?_⟩
    rw [← l1_rphi_walk cs χ t (χ.order + 1) ht1, l1_walk_end cs hirr χ t, Vert.rphi_black χ hb]
  · rintro ⟨j, hj, rfl⟩
    have ht1 : (if (χ.order + 1) % 2 = 0 then χ.colour (opp cs Set.univ j)
        else !χ.colour (opp cs Set.univ j)) = false := by
      rw [l1_stepCol_succ, ← l1_colour_opp cs hirr χ, l1_opp_opp, hj]
      rfl
    refine ⟨opp cs Set.univ j, (l1_stepCol_add_two _ _).trans ht1, ?_⟩
    rw [← l1_rphi_walk cs χ _ (χ.order + 1) ht1, l1_walk_end cs hirr χ, l1_opp_opp, Vert.rphi_black χ hj]

/-- (L1) (a): the levels `Π^(i)`, `i ≤ h + 1`, lie in `Φ_{≥-1}` (no irreducibility needed: `Bridge.rphi_bijOn`). -/
theorem levels_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ i, i ≤ χ.order + 1 → lev χ i ⊆ (↑(aPos cs) : Set (B →₀ ℝ)) := by
  intro i _
  have hmaps : Set.MapsTo (Rphi χ)^[i / 2] (↑(aPos cs) : Set (B →₀ ℝ)) ↑(aPos cs) :=
    (Bridge.rphi_bijOn cs χ).mapsTo.iterate (i / 2)
  unfold lev
  split_ifs
  · rintro _ ⟨x, ⟨j, _, rfl⟩, rfl⟩
    exact hmaps (Vert.neg_simpleRoot_mem_aPos cs j)
  · rintro _ ⟨x, ⟨j, _, rfl⟩, rfl⟩
    exact hmaps (Vert.simpleRoot_mem_aPos cs j)

/-- (L1) (b): every almost positive root lies in exactly one level `Π^(i)`, `i ≤ h + 1`. -/
theorem levels_part [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : ∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i := by
  intro a ha
  obtain ⟨t, j, hj1, hj2, hq⟩ := l1_walk_cover cs hirr χ a ha
  have hk : j - 1 ≤ χ.order + 1 := by omega
  have hex : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i := by
    cases hc : (if (j - 1) % 2 = 0 then χ.colour t else !χ.colour t)
    · exact ⟨j - 1, hk, (l1_mem_lev_iff cs χ _ a).2 ⟨t, hc, hq⟩⟩
    · refine ⟨χ.order + 1 - (j - 1), by omega, (l1_mem_lev_iff cs χ _ a).2 ⟨opp cs Set.univ t, ?_, ?_⟩⟩
      · rw [l1_stepCol_rev cs hirr χ t (j - 1) hk, hc]
        rfl
      · rw [← hq]
        exact ((l1_walk_eq_iff cs hirr χ t (opp cs Set.univ t) (j - 1) (χ.order + 1 - (j - 1)) hk
          (by omega)).2 (Or.inr ⟨rfl, by omega⟩)).symm
  obtain ⟨i, hi, hai⟩ := hex
  refine ⟨i, ⟨hi, hai⟩, ?_⟩
  rintro i' ⟨hi', hai'⟩
  obtain ⟨t1, h1, e1⟩ := (l1_mem_lev_iff cs χ i a).1 hai
  obtain ⟨t2, h2, e2⟩ := (l1_mem_lev_iff cs χ i' a).1 hai'
  rcases (l1_walk_eq_iff cs hirr χ t1 t2 i i' hi hi').1 (e1.trans e2.symm) with ⟨_, hii⟩ | ⟨ht, hs⟩
  · exact hii.symm
  · exfalso
    subst ht
    have hr := l1_stepCol_rev cs hirr χ t1 i hi
    rw [show χ.order + 1 - i = i' by omega, h2, h1] at hr
    exact absurd hr (by decide)

/-- (L1) (c): `R` maps `Π^(i)` onto `Π^((i + 2) mod (h + 2))` (by D5 for `i < h`; the content is `i = h, h + 1`). -/
theorem levels_shift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ i, i ≤ χ.order + 1 → Rphi χ '' lev χ i = lev χ ((i + 2) % (χ.order + 2)) := by
  intro i hi
  rw [l1_image_lev cs χ i]
  rcases Nat.lt_or_ge i χ.order with hlt | hge
  · rw [Nat.mod_eq_of_lt (by omega : i + 2 < χ.order + 2)]
  · rcases (show i = χ.order ∨ i = χ.order + 1 by omega) with rfl | rfl
    · rw [Nat.mod_self, l1_lev_top0 cs hirr χ]
    · have h1 : (χ.order + 1 + 2) % (χ.order + 2) = 1 := by
        rw [show χ.order + 1 + 2 = (χ.order + 2) + 1 by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, l1_lev_top1 cs hirr χ]

theorem levelsL1_at [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : LevelsL1 χ :=
  ⟨levels_sub cs χ, levels_part cs hirr χ, levels_shift cs hirr χ⟩

end OptApi

end F44
