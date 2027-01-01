/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GGinv

@[expose] public section

/-!
# The times of two linked clusters that contain all places of given times

HAND PROOF. (1) `shift_neg`: the set of the roots at the time `t + kh` is `(-1)^k` times the set at the time `t`.
(2) `later`, `earlier`: if a place is later than all places of the time `T` and is orthogonal to them in the sense of the cluster relation, then its time is `T + 1 + kh` for some `k ≥ 0`. Otherwise, after a shift by a multiple of `h`, expand its root by the roots of the times `T` and `T + 1` and pair it with its own weight: the result is positive, but the signs of the terms make it `≤ 0`. The same holds before `T`, with `T - 1 - kh`.
(3) `unitProof_FUSSSTAR`, `m ≥ 2`: let `x` and `y` be two linked clusters and `T = ⌊(m + 1)/2⌋ h + 1`. Let `x` contain all places of the time `0`, and let `x` (for even `m`) or `y` (for odd `m`) contain all places of the time `T`. By (2) each other place satisfies two congruences modulo `h`, one from the time `0` and one from the time `T`. As `h ≥ 2`, they agree only at the listed
times: the times of `x` are `0`, `T`, and for odd `m` also `T - h`; the times of `y` are `0`, `h`, `T`, and for even `m` also `T + h`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FUSSP1

open F1 F16 F74

def UNIT_FUSSSTAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → ∀ u : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) →
    ∀ T : ℤ, T = ((m : ℤ) + 1) / 2 * χ.order + 1 → (∀ a, IsPl cs χ a → a.1 = 0 → ∃ i, x i = a) →
      (Even m → ∀ a, IsPl cs χ a → a.1 = T → ∃ i, x i = a) → (Odd m → ∀ a, IsPl cs χ a → a.1 = T → ∃ j, y j = a) →
      (∀ i, (x i).1 = 0 ∨ (x i).1 = T ∨ (Odd m ∧ (x i).1 = T - χ.order)) ∧
      ∀ j, (y j).1 = 0 ∨ (y j).1 = χ.order ∨ (y j).1 = T ∨ (Even m ∧ (y j).1 = T + χ.order)

end FUSSP1

namespace MGAL

open SGAL SGAL.Gal Finset

variable {V : Type} [AddCommGroup V] [Module ℝ V] (G : Gal V)

theorem shift_neg (k : ℕ) (t : ℤ) (a : V) : a ∈ G.Fr (t + k * G.h) ↔ ((-1 : ℝ) ^ k) • a ∈ G.Fr t := by
  induction k generalizing a with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℕ) : ℤ) * G.h = (t + n * G.h) + G.h by push_cast; ring, G.neg_mem, ih, pow_succ]
    rw [show ((-1 : ℝ) ^ n * -1) • a = ((-1 : ℝ) ^ n) • -a by rw [smul_neg, ← neg_smul]; congr 1; ring]

/-- a letter that is later than a full frame and orthogonal to it -/
theorem later {T s : ℤ} {z : V} (hz : z ∈ G.Fr s) (h : T < s) (h0 : ∀ a ∈ G.Fr T, G.B (G.X z) a = 0) : ∃ k : ℕ, s = T + 1 + k * G.h := by
  have h2 := G.two_le
  obtain ⟨k, j, hk, hj⟩ : ∃ k j : ℕ, s = T + 1 + j + k * G.h ∧ j < G.h := by
    refine ⟨((s - T - 1) / G.h).toNat, ((s - T - 1) % G.h).toNat, ?_, ?_⟩
    · have e1 := Int.emod_nonneg (s - T - 1) (show (G.h : ℤ) ≠ 0 by omega)
      have e2 := Int.emod_add_mul_ediv (s - T - 1) G.h
      have e3 : 0 ≤ (s - T - 1) / G.h := Int.ediv_nonneg (by omega) (by omega)
      rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e3]; linarith [mul_comm (G.h : ℤ) ((s - T - 1) / G.h)]
    · have e1 := Int.emod_nonneg (s - T - 1) (show (G.h : ℤ) ≠ 0 by omega)
      have e2 := Int.emod_lt_of_pos (s - T - 1) (show (0 : ℤ) < G.h by omega)
      omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨k, by rw [hk]; push_cast; ring⟩
  exfalso
  rw [hk, shift_neg] at hz
  set z' := ((-1 : ℝ) ^ k) • z
  have h0' : ∀ a ∈ G.Fr T, G.B (G.X z') a = 0 := fun a ha => by
    change G.B (G.X (((-1 : ℝ) ^ k) • z)) a = 0
    rw [map_smul, map_smul, LinearMap.smul_apply, h0 a ha, smul_zero]
  have e := congrArg (G.B (G.X z')) (G.expand T z')
  rw [G.wt_self hz, map_sub, map_sum, map_sum, Finset.sum_eq_zero (s := G.Fr T) fun a ha => by rw [map_smul, h0' a ha, smul_zero], sub_zero] at e
  have : ∑ a ∈ G.Fr (T + 1), G.B (G.X z') (G.B (G.X a) z' • a) ≤ 0 := Finset.sum_nonpos fun a ha => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (G.wt_pos ha (by omega) (by omega) hz) (G.wt_nonpos hz (by omega) (by omega) ha)
  linarith

/-- a letter that is earlier than a full frame and orthogonal to it -/
theorem earlier {T s : ℤ} {z : V} (hz : z ∈ G.Fr s) (h : s < T) (h0 : ∀ a ∈ G.Fr T, G.B (G.X a) z = 0) : ∃ k : ℕ, s = T - 1 - k * G.h := by
  have h2 := G.two_le
  obtain ⟨k, j, hk, hj⟩ : ∃ k j : ℕ, s = T - 1 - j - k * G.h ∧ j < G.h := by
    refine ⟨((T - 1 - s) / G.h).toNat, ((T - 1 - s) % G.h).toNat, ?_, ?_⟩
    · have e1 := Int.emod_nonneg (T - 1 - s) (show (G.h : ℤ) ≠ 0 by omega)
      have e2 := Int.emod_add_mul_ediv (T - 1 - s) G.h
      have e3 : 0 ≤ (T - 1 - s) / G.h := Int.ediv_nonneg (by omega) (by omega)
      rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e3]; linarith [mul_comm (G.h : ℤ) ((T - 1 - s) / G.h)]
    · have e1 := Int.emod_nonneg (T - 1 - s) (show (G.h : ℤ) ≠ 0 by omega)
      have e2 := Int.emod_lt_of_pos (T - 1 - s) (show (0 : ℤ) < G.h by omega)
      omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨k, by rw [hk]; push_cast; ring⟩
  exfalso
  have hz' : ((-1 : ℝ) ^ (k + 1)) • z ∈ G.Fr (T - 1 - j + G.h) := by
    have e1 := (shift_neg G (k + 1) (T - 1 - j - k * G.h) (((-1 : ℝ) ^ (k + 1)) • z)).mpr (by
      rw [smul_smul, ← mul_pow]; norm_num; rw [← hk]; exact hz)
    rwa [show T - 1 - (j : ℤ) - k * G.h + ((k + 1 : ℕ) : ℤ) * G.h = T - 1 - j + G.h by push_cast; ring] at e1
  set z' := ((-1 : ℝ) ^ (k + 1)) • z
  have h0' : ∀ a ∈ G.Fr T, G.B (G.X a) z' = 0 := fun a ha => by
    change G.B (G.X a) (((-1 : ℝ) ^ (k + 1)) • z) = 0
    rw [map_smul, h0 a ha, smul_zero]
  clear_value z'
  refine ne_zero_of_mem hz' ?_
  have e := G.expand (T - 1) z'
  rw [sub_add_cancel, Finset.sum_eq_zero (s := G.Fr T) fun a ha => by rw [h0' a ha, zero_smul], zero_sub] at e
  rw [e, neg_eq_zero]
  refine Finset.sum_eq_zero fun b hb => ?_
  have e1 := G.cwt_nonneg hb (by omega) (by omega) hz'
  have e2 := G.wt_pos hb (by omega) (by omega) hz'
  have e3 := congrArg (G.B (G.X b)) e
  rw [map_neg, map_sum, Finset.sum_eq_single b] at e3
  · rw [map_smul, G.wt_self hb, smul_eq_mul, mul_one] at e3
    rw [show G.B (G.c (G.X b)) z' = 0 by linarith, zero_smul]
  · intro b' hb' hne; rw [map_smul, G.wt_orth hb hb' (Ne.symm hne), smul_zero]
  · intro h; exact absurd hb h

end MGAL

theorem FUSSP1.unitProof_FUSSSTAR : FUSSP1.UNIT_FUSSSTAR := by
  open FUSSP1 MGAL in
  classical
  intro B W _ _ M _ _ cs hM χ m hm x y hx hy u hl T hT hC0 hCe hCo
  have hL0 := per_pos cs χ m
  have hh : (SGINST.gal cs χ hM).h = χ.order := SGINST.gal_h cs χ hM
  have h2h : (2 : ℤ) ≤ χ.order := by exact_mod_cast two_le_ord cs χ hM
  have hper : per χ m = (m : ℤ) * χ.order + 2 := rfl
  have hlk := lnk_of_lkd cs χ hM hm hx hy hl
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have hmx : ∀ i, (x i).2 ∈ lf cs χ hM m x (x i).1 := fun i => (mem_lf cs χ hM hx).mpr ⟨i, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have hmy : ∀ j, (y j).2 ∈ lf cs χ hM m y (y j).1 := fun j => (mem_lf cs χ hM hy).mpr ⟨j, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have hcC : MClu (SGINST.gal cs χ hM) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m x) := clu_lft hL0 (eps_ne m) hbx
  have hcD : MClu (SGINST.gal cs χ hM) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m y) := clu_lft hL0 (eps_ne m) hby
  have full : ∀ (z : B → ℤ × (B →₀ ℝ)) (t : ℤ), (∀ a, IsPl cs χ a → a.1 = t → ∃ i, z i = a) → ∀ a ∈ (SGINST.gal cs χ hM).Fr t, ∃ i, z i = (t, a) := fun z t h a ha =>
    h (t, a) ((SGINST.mem_Frm cs χ).mp ha) rfl
  have f0 := full x 0 hC0
  set k0 : ℤ := ((m : ℤ) + 1) / 2 with hk0
  have k1 : 1 ≤ k0 := by omega
  have k2 : 2 * k0 ≤ m + 1 := by omega
  have k3 : (m : ℤ) ≤ 2 * k0 := by omega
  have T1 : (χ.order : ℤ) + 1 ≤ T := by
    have := mul_le_mul_of_nonneg_right k1 (show (0 : ℤ) ≤ χ.order by omega)
    rw [hT]; linarith
  have T2 : T + χ.order ≤ per χ m - 1 := by
    have := mul_le_mul_of_nonneg_right (show k0 + 1 ≤ m by omega) (show (0 : ℤ) ≤ χ.order by omega)
    rw [hT, hper]; linarith
  have x0 : ∀ i, (x i).1 = 0 ∨ ∃ k : ℕ, (x i).1 = 1 + k * χ.order := by
    intro i
    rcases eq_or_lt_of_le (hx.lbl i).2.1 with h | h
    · exact Or.inl h.symm
    · right
      obtain ⟨k, hk⟩ := later _ (hbx.fr i) h fun a ha => by
        obtain ⟨i', hi'⟩ := f0 a ha
        have := hbx.van i' i (by rw [hi']; exact h)
        rw [hi'] at this; exact this
      exact ⟨k, by rw [hh] at hk; linarith⟩
  have y0 : ∀ j, (y j).1 ≤ χ.order ∨ ∃ k : ℕ, (y j).1 = 1 + k * χ.order := by
    intro j
    rcases le_or_gt (y j).1 χ.order with h | h
    · exact Or.inl h
    · right
      obtain ⟨k, hk⟩ := later _ (hby.fr j) (T := 0) (by omega) fun a ha => by
        obtain ⟨i', hi'⟩ := f0 a ha
        have := hlk _ _ _ _ (hmx i') (hmy j) (by rw [hi', hh]; change (0 : ℤ) + _ + 1 ≤ _; omega) (by rw [hi']; change _ < (0 : ℤ) + _; have := (hy.lbl j).2.2; omega)
        rw [hi'] at this; exact this
      exact ⟨k, by rw [hh] at hk; linarith⟩
  have ar1 : ∀ k k' : ℕ, (1 : ℤ) + k * χ.order = T - 1 - k' * χ.order → False := by
    intro k k' h
    rw [hT] at h
    have h3 : (1 : ℤ) = (k0 - k - k') * χ.order := by linarith
    have := Int.eq_one_or_neg_one_of_mul_eq_one' h3.symm; omega
  have ar2 : ∀ k k' : ℕ, (1 : ℤ) + k * χ.order = T + 1 + k' * χ.order → False := by
    intro k k' h
    rw [hT] at h
    have h3 : (1 : ℤ) = (k - k0 - k') * χ.order := by linarith
    have := Int.eq_one_or_neg_one_of_mul_eq_one' h3.symm; omega
  have ar3 : ∀ k' : ℕ, 0 ≤ T - 1 - k' * χ.order → T - 1 - k' * χ.order ≤ χ.order → T - 1 - k' * χ.order = 0 ∨ T - 1 - (k' : ℤ) * χ.order = χ.order := by
    intro k' h1 h2
    have e : T - 1 - (k' : ℤ) * χ.order = (k0 - k') * χ.order := by rw [hT]; ring
    rw [e] at h1 h2 ⊢
    have a1 : 0 ≤ k0 - k' := by by_contra hc; have := mul_le_mul_of_nonneg_right (show k0 - k' ≤ -1 by omega) (show (0 : ℤ) ≤ χ.order by omega); omega
    have a2 : k0 - k' ≤ 1 := by by_contra hc; have := mul_le_mul_of_nonneg_right (show 2 ≤ k0 - k' by omega) (show (0 : ℤ) ≤ χ.order by omega); omega
    rcases (show k0 - k' = 0 ∨ k0 - k' = 1 by omega) with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring
  have ar4 : ∀ k : ℕ, T - χ.order ≤ 1 + k * χ.order → (1 : ℤ) + k * χ.order ≤ T + χ.order → (1 : ℤ) + k * χ.order = T - χ.order ∨ (1 : ℤ) + k * χ.order = T ∨ (1 : ℤ) + k * χ.order = T + χ.order := by
    intro k h1 h2
    rw [hT] at h1 h2 ⊢
    have a1 : -1 ≤ (k : ℤ) - k0 := by by_contra hc; have := mul_le_mul_of_nonneg_right (show (k : ℤ) - k0 ≤ -2 by omega) (show (0 : ℤ) ≤ χ.order by omega); nlinarith
    have a2 : (k : ℤ) - k0 ≤ 1 := by by_contra hc; have := mul_le_mul_of_nonneg_right (show 2 ≤ (k : ℤ) - k0 by omega) (show (0 : ℤ) ≤ χ.order by omega); nlinarith
    rcases (show (k : ℤ) = k0 - 1 ∨ (k : ℤ) = k0 ∨ (k : ℤ) = k0 + 1 by omega) with h | h | h
    · left; rw [h]; ring
    · right; left; rw [h]; ring
    · right; right; rw [h]; ring
  rcases Nat.even_or_odd m with he | ho
  · have f1 := full x T (hCe he)
    have xT : ∀ i, (x i).1 = 0 ∨ (x i).1 = T := by
      intro i
      rcases x0 i with h | ⟨k, hk⟩
      · exact Or.inl h
      right
      rcases lt_trichotomy (x i).1 T with h | h | h
      · exfalso
        obtain ⟨k', hk'⟩ := earlier _ (hbx.fr i) h fun a ha => by
          obtain ⟨i', hi'⟩ := f1 a ha
          have := hbx.van i i' (by rw [hi']; exact h)
          rw [hi'] at this; exact this
        rw [hh] at hk'; exact ar1 k k' (hk ▸ hk')
      · exact h
      · exfalso
        obtain ⟨k', hk'⟩ := later _ (hbx.fr i) h fun a ha => by
          obtain ⟨i', hi'⟩ := f1 a ha
          have := hbx.van i' i (by rw [hi']; exact h)
          rw [hi'] at this; exact this
        rw [hh] at hk'; exact ar2 k k' (hk ▸ hk')
    refine ⟨fun i => (xT i).elim Or.inl fun h => Or.inr (Or.inl h), fun j => ?_⟩
    rcases lt_or_ge (y j).1 T with h | h
    · obtain ⟨k', hk'⟩ := earlier _ (hby.fr j) h fun a ha => by
        obtain ⟨i', hi'⟩ := f1 a ha
        have h3 : (x i').1 = T := by rw [hi']
        have := hlk.two hcC (hmx i') (hmy j) (by rw [h3]; exact h) (by
          rw [h3, hh]
          have h4 : (m : ℤ) = 2 * k0 := by obtain ⟨r, hr⟩ := he; omega
          have := (hy.lbl j).2.1
          rw [hT, hper, h4]; nlinarith)
        rw [hi'] at this; exact this
      rw [hh] at hk'
      rcases y0 j with h4 | ⟨k, hk⟩
      · rcases ar3 k' (by rw [← hk']; exact (hy.lbl j).2.1) (by rw [← hk']; exact h4) with h5 | h5
        · left; rw [hk', h5]
        · right; left; rw [hk', h5]
      · exact absurd (hk ▸ hk') (fun h => ar1 k k' h)
    · rcases y0 j with h4 | ⟨k, hk⟩
      · omega
      rcases le_or_gt (y j).1 (T + χ.order) with h5 | h5
      · rcases ar4 k (by rw [← hk]; omega) (by rw [← hk]; exact h5) with h6 | h6 | h6
        · omega
        · right; right; left; rw [hk, h6]
        · right; right; right; exact ⟨he, by rw [hk, h6]⟩
      · exfalso
        obtain ⟨k', hk'⟩ := later _ (hby.fr j) (T := T) (by omega) fun a ha => by
          obtain ⟨i', hi'⟩ := f1 a ha
          have h3 : (x i').1 = T := by rw [hi']
          have := hlk _ _ _ _ (hmx i') (hmy j) (by rw [h3, hh]; omega) (by rw [h3]; have := (hy.lbl j).2.2; omega)
          rw [hi'] at this; exact this
        rw [hh] at hk'; exact ar2 k k' (hk ▸ hk')
  · have f1 := full y T (hCo ho)
    constructor
    · intro i
      rcases x0 i with h | ⟨k, hk⟩
      · exact Or.inl h
      right
      rcases lt_or_ge T (x i).1 with h | h
      · exfalso
        obtain ⟨k', hk'⟩ := later _ (hbx.fr i) h fun a ha => by
          obtain ⟨j', hj'⟩ := f1 a ha
          have h3 : (y j').1 = T := by rw [hj']
          have := hlk.two hcC (hmx i) (hmy j') (by rw [h3]; exact h) (by
            rw [h3, hh]
            have h4 : (m : ℤ) = 2 * k0 - 1 := by obtain ⟨r, hr⟩ := ho; omega
            by_contra hcon
            have h5 := (hx.lbl i).2.2
            rw [hT, hper, h4] at hcon
            rw [hper, h4] at h5
            have h6 : (2 : ℤ) ≤ k0 := by omega
            nlinarith)
          rw [hj'] at this; exact this
        rw [hh] at hk'; exact ar2 k k' (hk ▸ hk')
      · rcases lt_or_ge (x i).1 (T - χ.order) with h5 | h5
        · exfalso
          obtain ⟨k', hk'⟩ := earlier _ (hbx.fr i) (T := T) (by omega) fun a ha => by
            obtain ⟨j', hj'⟩ := f1 a ha
            have h3 : (y j').1 = T := by rw [hj']
            have := hlk _ _ _ _ (hmx i) (hmy j') (by rw [h3, hh]; omega) (by rw [h3]; have := (hx.lbl i).2.1; omega)
            rw [hj'] at this; exact this
          rw [hh] at hk'; exact ar1 k k' (hk ▸ hk')
        · rcases ar4 k (by rw [← hk]; exact h5) (by rw [← hk]; omega) with h6 | h6 | h6
          · right; exact ⟨ho, by rw [hk, h6]⟩
          · left; rw [hk, h6]
          · omega
    · intro j
      rcases lt_trichotomy (y j).1 T with h | h | h
      · obtain ⟨k', hk'⟩ := earlier _ (hby.fr j) h fun a ha => by
          obtain ⟨j', hj'⟩ := f1 a ha
          have := hby.van j j' (by rw [hj']; exact h)
          rw [hj'] at this; exact this
        rw [hh] at hk'
        rcases y0 j with h4 | ⟨k, hk⟩
        · rcases ar3 k' (by rw [← hk']; exact (hy.lbl j).2.1) (by rw [← hk']; exact h4) with h5 | h5
          · left; rw [hk', h5]
          · right; left; rw [hk', h5]
        · exact absurd (hk ▸ hk') (fun h => ar1 k k' h)
      · right; right; left; exact h
      · exfalso
        obtain ⟨k', hk'⟩ := later _ (hby.fr j) h fun a ha => by
          obtain ⟨j', hj'⟩ := f1 a ha
          have := hby.van j' j (by rw [hj']; exact h)
          rw [hj'] at this; exact this
        rw [hh] at hk'
        rcases y0 j with h4 | ⟨k, hk⟩
        · omega
        · exact ar2 k k' (hk ▸ hk')
